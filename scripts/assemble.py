"""Materialize one Lean tree with the exact source union of the three proofs."""
from pathlib import Path
import json, hashlib, subprocess, os
from collections import Counter
base = Path(__file__).resolve().parents[1]
proof = base/"Proof"
ev = base/"evidence"
ev.mkdir(exist_ok=True)
def write_new(rel,v):
    p = proof/rel
    if p.exists():
        if p.read_bytes() != v:
            raise RuntimeError("local file differs: "+rel)
        return
    p.parent.mkdir(parents=True,exist_ok=True)
    p.write_bytes(v)
def digest(b):
    return hashlib.sha256(b).hexdigest()
files = {}
values = {}
members = {}
pins = None
tc = None
for name, count in (("A",165),("B",303),("CD",459)):
    src = base/"studies"/name/"Proof"
    config = json.loads((src/"lake-manifest.json").read_bytes())
    config["name"] = "vacuum_series"
    toolchain = (src/"lean-toolchain").read_text().strip()
    if pins is not None and (pins != config or tc != toolchain):
        raise RuntimeError("dependency mismatch")
    pins,tc = config,toolchain
    paths = sorted([*src.glob("*.lean"), *src.glob("[BTRN]*/*.lean")])
    if len(paths) != count:
        raise RuntimeError(name)
    for p in paths:
        rel = p.relative_to(src).as_posix()
        data = p.read_bytes()
        if rel in values and values[rel] != data:
            raise RuntimeError("conflicting source "+rel)
        values[rel] = data
        files[rel] = digest(data)
        members.setdefault(rel,[]).append(name)
if len(files) != 526:
    raise RuntimeError("source count")
for rel,v in sorted(values.items()):
    write_new(rel,v)
write_new("lake-manifest.json",(json.dumps(pins,indent=2,ensure_ascii=False)+"\n").encode())
write_new("lean-toolchain",(tc+"\n").encode())
text=(base/"studies/CD/Proof/lakefile.toml").read_text().replace("nonlinear_returns","vacuum_series")
text=text.replace('defaultTargets = ["Nonlinear"]','defaultTargets = ["Transition", "Repeated", "Nonlinear", "Common"]')
text+='\n[[lean_lib]]\nname = "Common"\n'
write_new("lakefile.toml",text.encode())
if (base/"integration/Common.lean").is_file():
    write_new("Common.lean",(base/"integration/Common.lean").read_bytes())
groups=Counter("+".join(v) for v in members.values())
report=dict(toolchain=tc,manifest_name_only_normalized=True,groups=dict(sorted(groups.items())),
            distinct=len(files),files={k:dict(sources=members[k],sha256=files[k]) for k in sorted(files)})
(ev/"union.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print("Project modules",len(files),groups)
