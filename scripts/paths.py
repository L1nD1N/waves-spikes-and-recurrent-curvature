"""Trace selected dependencies through the project part of the proof graph."""
from collections import defaultdict, deque
from pathlib import Path
import json
base = Path(__file__).resolve().parents[1]
ev = base/'evidence'
roots = (base/'audit/roots.txt').read_text(encoding="utf-8").split()
edges = defaultdict(set)
for line in (ev/'direct-uses.tsv').read_text(encoding="utf-8").splitlines():
    a,b = line.split('\t')
    if b.startswith(("Common.","_private.Common.","Nonlinear.","_private.Nonlinear.","Transition.","Repeated.","Bianchi","_private.Transition.","_private.Repeated.","_private.Bianchi")):
        edges[a].add(b)

def shortest(entry):
    paths = {entry:[entry]}
    queue = deque(paths)
    while queue:
        cur = queue.popleft()
        for other in sorted(edges.get(cur,())):
            if other not in paths:
                paths[other] = paths[cur]+[other]
                queue.append(other)
    return paths


checks={
  "Common.common_returns":[
    "Common.interchange_fails","Common.finite_time",
    "Common.passages_of_returns","Common.center_of_returns","Common.readings_of_returns",
    "Transition.Passage.one_transition","Repeated.Returns.augmented","Repeated.Returns.at_events",
    "Nonlinear.physical_alternative","Nonlinear.sharp_dense","Nonlinear.physical_captured",
    "Nonlinear.Gate.density_of_capture","Bianchi51.typical_attractor"],
  "Common.exact_layer":[
    "Common.layer_of_solution","Nonlinear.Layer.Jet","Nonlinear.Joint.rates",
    "Nonlinear.exact_solution","Nonlinear.Ehlers.SolutionAt"],
  "Nonlinear.Layer.modulation_integral":["Nonlinear.Layer.Jet"],
  "Nonlinear.Joint.cancellation":[],
  "Nonlinear.dense_null":["Nonlinear.sharp_dense","Nonlinear.Gate.null_basin"]
}
report={}
rows=["entry\tdependency\tedges\tshortest_project_path"]
for k,terms in checks.items():
    if k not in roots:
        raise RuntimeError(k)
    paths=shortest(k)
    for name in terms:
        if name not in paths:
            raise RuntimeError("no path from "+k+" to "+name)
    selected=sorted(set(terms)|(set(paths)&set(roots)))
    for name in selected:
        path=paths[name]
        rows.append("\t".join((k,name,str(len(path)-1)," -> ".join(path))))
    report[k]=dict(project_nodes=len(paths),root_count=len(set(paths)&set(roots)),
                   required_dependencies=terms)
(ev/"paths.tsv").write_text("\n".join(rows)+"\n",encoding="utf-8",newline="\n")
(ev/"paths.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8",newline="\n")
print("Checked",len(rows)-1,"selected paths.")
