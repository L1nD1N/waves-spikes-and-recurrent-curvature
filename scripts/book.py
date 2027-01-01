"""Build the collected edition, remapping each article's named destinations.

The LaTeX source of the overview is typeset in a temporary directory.
All original page images and hyperlink targets are checked after binding.
"""
import argparse, hashlib, json, shutil, subprocess, sys, tempfile
from pathlib import Path
import fitz

root=Path(__file__).resolve().parents[1]
def sha(b):
    return hashlib.sha256(b).hexdigest()
def require(value, message):
    if not value:
        raise ValueError(message)
def raster(p):
    pix=p.get_pixmap(matrix=fitz.Matrix(1.3,1.3),alpha=False)
    return sha(pix.samples)
def relative_point(doc, dest):
    pt=fitz.Point(dest.get("to",(0,0)))
    if dest["kind"]==fitz.LINK_NAMED:
        pt=pt*doc[dest["page"]].transformation_matrix
    return pt

def typeset(tmp):
    folder=root/"book"
    shutil.copyfile(folder/"overview.tex",tmp/"overview.tex")
    subprocess.run([sys.executable,"-B",str(root/"scripts/cover.py"),str(tmp/"profiles.tex")],
                    check=True)
    require((tmp/"profiles.tex").read_bytes()==(folder/"profiles.tex").read_bytes(),"cover curves")
    subprocess.run(["tectonic","--keep-logs","overview.tex"],cwd=tmp,check=True)
    log=(tmp/"overview.log").read_text(encoding="utf-8",errors="replace")
    require(not any(k in log for k in ("Overfull","Missing character","LaTeX Warning:")),"LaTeX warning")
    return tmp/"overview.pdf"

def bind(out,front):
    parts=[
      ("", front, "Introduction and joint results",6),
      ("A", root/"studies/A/paper/paper.pdf", "One curvature transition",29),
      ("B", root/"studies/B/paper/paper.pdf", "One wave through many transitions",16),
      ("C", root/"studies/CD/pulse/pulse.pdf", "Formation and resolution of vacuum spikes",41),
      ("D", root/"studies/CD/paper/paper.pdf", "Dense Kasner capture and loss of recurrence",31)]
    extras={
      ("C",2):[(2,"Theorem 2. Narrowing and the proper length law")],
      ("C",3):[(3,"Theorem 3. Two pulses and a common outgoing arc"),
               (10,"Corollary 10. A single freely falling observer")],
      ("D",0):[(1,"Theorem 1. The curvature alternative")],
      ("D",2):[(3,"Theorem 3. Dense capture by one saddle")],
      ("D",5):[(7,"Theorem 7. A common compact support")],
      ("D",6):[(8,"Theorem 8. The escaping spatial profile")],
      ("D",8):[(9,"Theorem 9. A family on one past cone")]}
    combined=fitz.open()
    toc,links,labels,pixels,sections=[],[],[],[],{}
    for letter,file,title,expected in parts:
        with fitz.open(file) as src:
            start=len(combined)
            require(expected==len(src),title)
            require("L1nD1N" in src.metadata["author"] and
                    "OpenAI Codex" in src.metadata["author"],"missing byline")
            combined.insert_pdf(src,links=False,annots=False)
            labels.append(dict(startpage=start,prefix=letter+"-" if letter else "",
                               style="D" if letter else "r",firstpagenum=1))
            sections[letter or "Introduction"]=dict(first=start+1,last=start+expected,
                title=src.metadata["title"],source_sha256=sha(file.read_bytes()) if letter else None)
            toc.append([1,(letter+"  |  " if letter else "")+title,start+1])
            named=src.resolve_names()
            for i,(lev,text,n,d) in enumerate(src.get_toc(simple=False)):
                require(1<=n<=len(src), "outline")
                point=relative_point(src,d)
                toc.append([1+lev,text,start+n,
                            dict(kind=fitz.LINK_GOTO,page=start+n-1,to=point,zoom=0)])
                for thm,desc in extras.get((letter,i),[]):
                    rr=named["theorem."+str(thm)]
                    target=start+rr["page"]
                    to=fitz.Point(rr["to"])*src[rr["page"]].transformation_matrix
                    toc.append([3,desc,target+1,dict(kind=fitz.LINK_GOTO,page=target,to=to,zoom=0)])
            for j,p in enumerate(src):
                pixels.append(raster(p))
                for link in p.get_links():
                    rect=link["from"]
                    if link["kind"]==fitz.LINK_URI:
                        require(link["uri"].startswith("https://"),"non-HTTPS citation")
                        rec=dict(kind=fitz.LINK_URI,uri=link["uri"])
                    else:
                        require(link["kind"] in (fitz.LINK_NAMED,fitz.LINK_GOTO),"unexpected link")
                        require(0<=link["page"]<len(src),"bad destination")
                        rec=dict(kind=fitz.LINK_GOTO,page=start+link["page"],
                                 to=relative_point(src,link),zoom=0)
                    links.append((start+j,dict(rec,**{"from":rect})))
    for letter in "ABCD":
        p=combined[1]
        rects=[r for r in p.search_for("PART "+letter) if r.x0<90]
        require(len(rects)==1,"part heading")
        r=rects[0]
        links.append((1,{"kind":fitz.LINK_GOTO,"from":fitz.Rect(r.x0-2,r.y0-2,522,r.y1+23),
                         "page":sections[letter]["first"]-1,"to":fitz.Point(0,0),"zoom":0}))
    for n,link in links:
        combined[n].insert_link(link)
    combined.set_toc(toc,collapse=1)
    combined.set_page_labels(labels)
    combined.set_metadata(dict(title="Waves, spikes and recurrent curvature",
        author="L1nD1N and OpenAI Codex (AI co-author)",
        subject="Four studies of vacuum spacetimes with two spatial symmetries",
        keywords="general relativity, vacuum Einstein equations, Bianchi cosmology, Lean 4"))
    combined.save(out,garbage=3,deflate=True,no_new_id=True)
    combined.close()
    with fitz.open(out) as book:
        require(len(book)==123 and book.get_page_labels()==labels,"pagination")
        require([(a,b,c) for a,b,c in book.get_toc()]==[tuple(e[:3]) for e in toc],"bookmarks")
        remaining={}
        for i,t in links:
            remaining.setdefault(i,[]).append(t)
        for i,p in enumerate(book):
            require(raster(p)==pixels[i],"changed page "+str(i+1))
            ls=p.get_links()
            targets=remaining.get(i,[])
            require(len(targets)==len(ls),"link count on "+str(i+1))
            for actual,exp in zip(ls,targets):
                require(actual["kind"]==exp["kind"] and
                        max(abs(a-b) for a,b in zip(actual["from"],exp["from"]))<0.03,"annotation")
                if actual["kind"]==fitz.LINK_URI:
                    require(actual["uri"]==exp["uri"],"citation target")
                else:
                    require(actual["page"]==exp["page"] and
                            abs(actual["to"]-exp["to"])<0.03,"internal link target "+str(i+1))
    return dict(pages=len(pixels),sections=sections,bookmarks=len(toc),links=len(links),
                external_links=sum(l["kind"]==fitz.LINK_URI for _,l in links),
                matching_rendered_pages=len(pixels),pixel_scale=1.3,pymupdf=fitz.VersionBind,
                pages_rgb_sha256=pixels)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--write",action="store_true",help="replace volume and report in the working copy")
    args=parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="vacuum-book-") as work:
        tmp=Path(work)
        path=tmp/"collection.pdf"
        report=bind(path,typeset(tmp))
        dest=root/"book/collection.pdf"
        audit=root/"evidence/book.json"
        if args.write:
            shutil.copyfile(path,dest)
            report["pdf_sha256"]=sha(dest.read_bytes())
            audit.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
        else:
            old=json.loads(audit.read_bytes())
            require(old.pop("pdf_sha256")==sha(dest.read_bytes()),"distributed volume digest")
            require(old==report,"comparison against the supplied report")
        print("Matched",report["pages"],"rendered pages,",report["bookmarks"],
              "bookmarks and",report["links"],"links.")

if __name__=="__main__":
    main()
