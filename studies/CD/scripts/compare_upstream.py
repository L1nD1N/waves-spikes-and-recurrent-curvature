"""Optional comparison against the committed Git blobs of the two public source repositories and the archived recurrence manuscript."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess, zipfile

base=Path(__file__).resolve().parents[1]
ev=base/'evidence'
args=argparse.ArgumentParser(description=__doc__)
args.add_argument("attractor",type=Path)
args.add_argument("transfer",type=Path)
args.add_argument("recurrence_archive",type=Path)
a=args.parse_args()
known=json.loads((ev/'upstream.json').read_text(encoding="utf-8-sig"))
groups=[
    (a.attractor, "bianchi-vi-essential-attractor","e18d56274ec981f2adede12c464d4758ab053489",
     "Proof/Bianchi",240),
    (a.transfer, "exceptional-vi-wave-transfer","df698c0712cad6b4a2e530e73ed7015ba63cb735",
     "Proof/Transition/",130)]
results=[]
for repo,slug,rev,prefix,n in groups:
    selected=sorted(path for path in known if path.startswith(prefix))
    if len(selected)!=n:
        raise ValueError(f"{slug} wrong source count")
    listing=subprocess.check_output(["git","-C",str(repo),"ls-tree","-r",rev,"--","Proof"])
    blobs={}
    for line in listing.decode().splitlines():
        info,path=line.split("\t")
        mode,kind,oid=info.split()
        if kind=="blob" and mode=="100644":
            blobs[path]=oid
    for path in selected:
        data=(base/path).read_bytes()
        oid=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()
        if oid!=blobs.get(path) or hashlib.sha256(data).hexdigest()!=known[path]:
            raise RuntimeError(f"source mismatch {path}")
    results.append(dict(repository=f"https://github.com/L1nD1N/{slug}",commit=rev,
                        prefix=prefix,git_blob_matches=n))
n=sum(t['git_blob_matches'] for t in results)
assert n==370
sha=hashlib.sha256(a.recurrence_archive.read_bytes()).hexdigest()
if sha!='ebda4282b3fd2f04f98fdf1fb15281d2a92090fd701f0a5b38a3186fe7787cdf':
    raise ValueError("unexpected archive")
prior=sorted(path for path in known if path.startswith("Proof/Repeated/"))
with zipfile.ZipFile(a.recurrence_archive) as z:
    for path in prior:
        data=(base/path).read_bytes()
        if data!=z.read('exceptional-vi-recurrent-waves/'+path) or hashlib.sha256(data).hexdigest()!=known[path]:
            raise RuntimeError(f"source mismatch {path}")
results.append(dict(archive="exceptional-vi-recurrent-waves.zip", sha256=sha,
                    prefix="Proof/Repeated/",archived_matches=len(prior)))
if n+len(prior)!=len(known):
    raise RuntimeError("unaccounted file")
(ev/"upstream-comparison.json").write_text(json.dumps(results,indent=2)+"\n",
                                           encoding="utf-8",newline="\n")
print("Confirmed",len(known),"archived or committed sources.")
