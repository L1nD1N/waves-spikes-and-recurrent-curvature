"""Check the frozen component inventories against the compiled joint project."""
from pathlib import Path
import os,json,subprocess,re,hashlib,time
from datetime import datetime,timezone
base=Path(__file__).resolve().parents[1]
proof=base/"Proof"
ev=base/"evidence"
env=dict(os.environ,LEAN_NUM_THREADS="2")
def now():
    return datetime.now(timezone.utc).isoformat()
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def save(name,data):
    name.write_text(data,encoding="utf-8",newline="\n")
def require(value,error):
    if not value:
        raise RuntimeError(error)
common=base/"integration/Common.lean"
target=proof/"Common.lean"
if not target.exists():
    target.write_bytes(common.read_bytes())
require(sha(target)==sha(common),"different joint file")
require(json.loads((ev/"union-build.json").read_bytes())["exit"]==0,"build all components first")
record=dict(start_utc=now(),source_sha256=sha(common),command="lake --no-ansi build Common")
with (ev/"common-build.log").open("wb") as fd:
    p=subprocess.run(["lake","--no-ansi","build","Common"],cwd=proof,env=env,
                     stdout=fd,stderr=subprocess.STDOUT)
record.update(end_utc=now(),exit=p.returncode)
save(ev/"common-build.json",json.dumps(record,indent=2)+"\n")
p.check_returncode()
cmd=["lake","env","lean","-j1","--run","../audit/Inventory.lean"]
res=subprocess.run(cmd,cwd=proof,env=env,stdout=subprocess.PIPE,check=True)
actual=dict(s.split("\t") for s in res.stdout.decode("utf-8-sig").splitlines())
expected={}
for k,n in (("A",1190),("B",145),("CD",407)):
    folder=base/"studies"/k
    data=dict(line.split("\t") for line in (folder/"evidence/entry-points.tsv").read_text(
        encoding="utf-8-sig").splitlines())
    check=(folder/"audit/roots.txt").read_text(encoding="utf8").splitlines()
    require(len(data)==n and sorted(data)==check and not (expected.keys() & data.keys()),k)
    expected.update(data)
extra = re.findall(r"^theorem\s+([a-zA-Z0-9_]+)",common.read_text(encoding="utf8"),flags=re.M)
require(len(set(extra))==len(extra)==11,"joint declaration list")
expected.update({"Common."+name:"Common" for name in extra})
for k,v in expected.items():
    require(actual.get(k)==v,"compiled module mismatch for "+k+" in "+v)
roots=sorted(expected)
save(ev/"entry-points.tsv","".join(k+"\t"+expected[k]+"\n" for k in roots))
save(base/"audit/roots.txt","".join(k+"\n" for k in roots))
save(base/"audit/Axioms.lean","import Common\n\n"+"".join("#print axioms "+k+"\n" for k in roots))
print("Verified",len(roots),"declarations under the joint import.")
