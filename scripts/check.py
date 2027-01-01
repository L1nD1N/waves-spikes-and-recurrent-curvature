"""Verify the collection, the three frozen studies and the joint evidence."""
from pathlib import Path, PurePosixPath
import argparse, hashlib, json, re, subprocess, sys
root=Path(__file__).resolve().parents[1]
ev=root/"evidence"
opt=argparse.ArgumentParser(description=__doc__)
opt.add_argument("--after-build",action="store_true",help="verify regenerated top-level evidence and materialized proof")
args=opt.parse_args()
def check(value,why):
    if not value:
        raise ValueError(why)
def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()
def read(file):
    return file.read_text(encoding="utf-8-sig")
def report(n):
    return json.loads(read(ev/(n+".json")))
def manifest(p):
    data={}
    for v in read(p/"SHA256SUMS").splitlines():
        sha,name=v.split("  ",1)
        rel=PurePosixPath(name)
        check(not rel.is_absolute() and ".." not in rel.parts and ":" not in name
              and "\\" not in name and str(rel)==name and name not in data
              and re.fullmatch(r"[a-f0-9]{64}",sha),name)
        data[name]=sha
    return data

files=manifest(root)
for name,h in files.items():
    if args.after_build and name.startswith("evidence/"):
        continue
    check(digest(root/name)==h,"integrity "+name)
for rel in ("README.md","integration/Common.lean","book/collection.pdf","book/overview.tex",
            "audit/Contract.lean","scripts/verify.py","scripts/check.py","LICENSE","LICENSE-TEXT.md"):
    check(rel in files,rel)
studies=report("editions")
union=report("union")
info=report("verification")
sources=info["sources"]
roots=read(root/"audit/roots.txt").splitlines()
names={}
merged={}
pins=[]
for k in ("A","B","CD"):
    sub=root/"studies"/k
    rec=studies[k]
    check(rec["all_archived_files_identical"] and rec["component_manifest_sha256"]==digest(sub/"SHA256SUMS"),
          "component inventory "+k)
    m=manifest(sub)
    check(rec["file_count"]==len(m)+1 and {p[len("studies/"+k+"/"):] for p in files if p.startswith("studies/"+k+"/")}
          == set(m)|{"SHA256SUMS"},"edition "+k)
    check(all(files["studies/"+k+"/"+p]==v for p,v in m.items()),"edition hashes "+k)
    subprocess.run([sys.executable,"-B","scripts/check_bundle.py"],cwd=sub,check=True)
    for p,d in m.items():
        if p.startswith("Proof/") and p.endswith(".lean"):
            key=p[6:]
            if key not in merged:
                merged[key]=dict(sources=[],sha256=d)
            check(merged[key]["sha256"]==d,"source conflict "+key)
            merged[key]["sources"].append(k)
    for line in read(sub/"evidence/entry-points.tsv").splitlines():
        a,b=line.split("\t")
        check(a not in names,a)
        names[a]=b
    pin=json.loads(read(sub/"Proof/lake-manifest.json"))
    pin["name"]="vacuum_series"
    pins.append(pin)
    check(read(sub/"Proof/lean-toolchain").strip()==union["toolchain"],"toolchain")
check(pins[0]==pins[1]==pins[2],"external dependencies")
check(len(merged)==union["distinct"]==526 and union["files"]==merged,"source union")
check(all(sources["Proof/"+p]==v["sha256"] for p,v in merged.items()),"formal inputs")
check(sources["Proof/Common.lean"]==files["integration/Common.lean"]==report("common-build")["source_sha256"],"joint source")
expected_inputs={"Proof/"+str(k) for k in merged}
expected_inputs.update({"Proof/Common.lean","Proof/lean-toolchain","Proof/lakefile.toml","Proof/lake-manifest.json",
                       "audit/roots.txt","audit/Contract.lean","audit/Replay.lean","audit/Inventory.lean","audit/Axioms.lean"})
check(set(sources)==expected_inputs,"source inventory")
for p,h in sources.items():
    if p.startswith("audit/"):
        check(files[p]==h,"audit file "+p)
    if args.after_build:
        check(digest(root/p)==h,"built file "+p)
for s in re.findall(r"^theorem\s+([a-zA-Z0-9_]+)",read(root/"integration/Common.lean"),re.M):
    names["Common."+s]="Common"
attrib=dict(line.split("\t") for line in read(ev/"entry-points.tsv").splitlines())
check(len(roots)==1753 and roots==info["roots"]==sorted(names) and names==attrib,"root set")
check(re.findall(r"^#print axioms (.+)$",read(root/"audit/Axioms.lean"),re.M)==roots,"queries")
check(len(sources)==535 and report("union-build")["exit"]==report("common-build")["exit"]==0,"build")
check(info["dependency_pins_verified"] and len(report("pins"))==len(pins[0]["packages"])==9,"pins")
for pkg,pin in zip(pins[0]["packages"],report("pins")):
    check(pin["rev"]==pkg["rev"] and pin["package"]==pkg["name"] and pin["matches_manifest"]
          and pin["tracked_changes"]==pin["untracked_nonignored_lean_files"]==0,"package "+pkg["name"])
for key in ("version","contract","axioms","replay","nanoda"):
    check(info[key]["exit"]==0 and info[key]["sha256"]==digest(ev/(key+".log")),key)
ax=re.findall(r"'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",read(ev/"axioms.log"))
check([n for n,_ in ax]==roots,"axiom coverage")
for n,v in ax:
    check(set(filter(None,v.split(", ")))<={"propext","Classical.choice","Quot.sound"},n)
replay=read(ev/"replay.log")
check("roots 1753, transitive closure 62079" in replay and
      "PASS: empty kernel accepted and matched 62079 declarations" in replay,"replay")
check(info["export"]["theorem_records_verified"]==1753 and info["export"]["bytes"]>0
      and info["export"]["entry_points"]==189 and re.fullmatch(r"[a-f0-9]{64}",info["export"]["sha256"]),"export")
dot=read(ev/"modules.dot")
nodes=set(re.findall(r'^  "([^"]+)" \[fillcolor=',dot,re.M))
links=re.findall(r'^  "([^"]+)" -> "([^"]+)";',dot,re.M)
check(nodes=={k[:-5].replace("/",".") for k in merged}|{"Common"} and len(links)==775
      and all(a in nodes and b in nodes for a,b in links),"module graph")
edges=set(x for x in read(ev/"direct-uses.tsv").splitlines())
check(len(edges)==610173,"direct references")
pairs=set()
for v in read(ev/"paths.tsv").splitlines()[1:]:
    a,b,n,text=v.split("\t")
    p=text.split(" -> ")
    check(p[0]==a and p[-1]==b and len(p)==int(n)+1,"path "+a)
    check(all(u+"\t"+v in edges for u,v in zip(p,p[1:])),"edge "+a+" "+b)
    pairs.add((a,b))
check(len(pairs)==1041,"selected path count")
for a,data in report("paths").items():
    for b in data["required_dependencies"]:
        check((a,b) in pairs,a+" "+b)
for b in ["Transition.Passage.one_transition","Repeated.Returns.at_events",
          "Nonlinear.physical_alternative","Common.interchange_fails"]:
    check(("Common.common_returns",b) in pairs,"joint statement "+b)
check(("Common.exact_layer","Nonlinear.Layer.Jet") in pairs,"layer")
book=report("book")
check(book["pages"]==book["matching_rendered_pages"]==len(book["pages_rgb_sha256"])==123
      and book["bookmarks"]==93 and book["links"]==959 and book["external_links"]==66
      and book["pdf_sha256"]==digest(root/"book/collection.pdf"),"book")
for part,rel in (("A","A/paper/paper"),("B","B/paper/paper"),("C","CD/pulse/pulse"),("D","CD/paper/paper")):
    check(book["sections"][part]["source_sha256"]==files["studies/"+rel+".pdf"],"article "+part)
print("Joint audit verified:",len(roots),"named theorems,",len(sources),"formal inputs,",
      len(pairs),"paths,",book["pages"],"pages.")
print("Project build and evidence verified." if args.after_build else
      f"All {len(files)} listed files passed SHA-256 verification.")
