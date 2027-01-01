"""Rebuild both papers in a temporary directory and compare rendered pages.

Uses Tectonic and PyMuPDF. No distributed PDF is overwritten.
"""
import json, sys, re, hashlib, subprocess, shutil, tempfile
from pathlib import Path
import fitz

root = Path(__file__).resolve().parents[1]
def sha(data):
    return hashlib.sha256(data).hexdigest()

def inspect(path):
    with fitz.open(path) as doc:
        author = doc.metadata["author"]
        if "L1nD1N" not in author or "OpenAI Codex" not in author:
            raise RuntimeError("author metadata")
        fonts, pages, links = set(), [], 0
        for page in doc:
            words = page.get_text()
            if "??" in words or "\ufffd" in words:
                raise RuntimeError(f"unresolved text on page {page.number+1}")
            fonts.update(r[0] for r in page.get_fonts())
            for a in page.get_links():
                uri = a.get("uri", "")
                if uri and not uri.startswith("https://"):
                    raise RuntimeError("unexpected external link")
                if a["kind"] == fitz.LINK_GOTO and not 0 <= a.get("page",-1) < len(doc):
                    raise RuntimeError("internal link outside the document")
                links += 1
            pix = page.get_pixmap(matrix=fitz.Matrix(1.3,1.3),alpha=False)
            pages.append(sha(pix.samples))
        if not fonts or not all(doc.extract_font(i)[3] for i in fonts):
            raise RuntimeError("a font was not embedded")
        return dict(title=doc.metadata["title"],author=author,pages=len(doc),
                    embedded_fonts=len(fonts),links=links,page_rgb_sha256=pages)

report = dict(tectonic=subprocess.check_output(["tectonic","--version"],text=True).strip(),
              pymupdf=fitz.VersionBind,scale=1.3)
with tempfile.TemporaryDirectory(prefix="vacuum-typeset-") as name:
    tmp = Path(name)
    (tmp/"scripts").mkdir()
    shutil.copyfile(root/"scripts/figure.py",tmp/"scripts/figure.py")
    for d, length in [("paper",31),("pulse",41)]:
        work = tmp/d
        work.mkdir()
        for source in (root/d).glob("*.tex"):
            shutil.copyfile(source,work/source.name)
        if d == "paper":
            subprocess.run([sys.executable,"-B",str(tmp/"scripts/figure.py")],cwd=work,check=True)
            if (work/"figure.tex").read_bytes() != (root/"paper/figure.tex").read_bytes():
                raise RuntimeError("figure changed")
        run = subprocess.run(["tectonic","--keep-logs",d+".tex"],cwd=work,
                             stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output = run.stdout.decode("utf-8","replace")
        if run.returncode:
            raise RuntimeError(output)
        log = (work/(d+".log")).read_text(encoding="utf-8",errors="replace")
        if re.search(r"undefined (?:references|citations)|Overfull|Missing character|multiply defined|LaTeX Warning:",log,re.I):
            raise RuntimeError("typesetting warning in "+d)
        a,b = inspect(root/d/(d+".pdf")),inspect(work/(d+".pdf"))
        if a != b or a["pages"] != length:
            raise RuntimeError("checking pages, links and metadata failed for "+d)
        report[d] = dict(**a,match=True,pdf_sha256=sha((root/d/(d+".pdf")).read_bytes()),
                         fontconfig_message="Fontconfig error" in output)
        print(d,a['pages'],"matching pages,",a['embedded_fonts'],"embedded fonts,",a["links"],"links")
(root/"evidence/manuscripts.json").write_text(json.dumps(report,indent=2)+"\n",
                                              encoding="utf-8",newline="\n")
