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
    if b.startswith(("Nonlinear.","_private.Nonlinear.","Transition.","Repeated.","Bianchi","_private.Transition.","_private.Repeated.","_private.Bianchi")):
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


# Test chains of actually used constants, including types and private lemmas.
# No edges are inferred from the prose or the outside example.
keys = {
    'physical_alternative':['discontinuity','sharp_dense','physical_recurs','physical_tail',
         'actualJet_transformedJet','Wedge.returns_physical_rank','Wedge.sharp_physical_rank',
         'exact_solution','initial_reading','initial_c','initial_z','initial_N'],
    'nonlinear_alternative':['discontinuity','recurrent_focus','spatial_focus','frame_colors',
         'smooth_approach','positive_end','alternating','sharp_dense','exact_solution'],
    'dense_null':['sharp_dense','Gate.null_basin'],
    'sharp_dense':['Gate.density_of_capture','Trap.aim'],
    'physical_returns':['physical_eq'],
    'physical_captured':['physical_eq'],
    'Wedge.returns_physical_rank':['Wedge.returns_limit','Wedge.physical_rank'],
    'Wedge.sharp_physical_rank':['Wedge.sharp_limit','Wedge.physical_rank'],
    'Alternates.signs':[],
    'Layer.modulation_integral':[],
    'Layer.Column.reconstruction':[],
    'Layer.Trajectory.reflection':[],
    'Layer.Trajectory.width_bound':[],
    'Layer.perturbed_law':[],
    'Joint.cancellation':[],
    'Joint.terminal_arc':[],
}
out = ['entry\\tdependency\\tedges\\tshortest_project_path']
counts = {}
for k,required in keys.items():
    entry = 'Nonlinear.'+k
    if entry not in roots:
        raise RuntimeError(entry+' missing')
    paths = shortest(entry)
    for req in required:
        if 'Nonlinear.'+req not in paths:
            raise RuntimeError(f"No recorded path from {entry} to {req}")
    if k in ('physical_alternative','nonlinear_alternative'):
        for name in ('Bianchi51.typical_attractor',):
            if name not in paths:
                raise RuntimeError(f"No recorded path from {entry} to {name}")
            path=paths[name]
            out.append('\t'.join([entry,name,str(len(path)-1),' -> '.join(path)]))
    counts[entry] = dict(project_nodes=len(paths),audit_roots=len(set(roots)&set(paths)))
    for name in sorted(set(roots)&set(paths)):
        path = paths[name]
        out.append('\t'.join([entry,name,str(len(path)-1),' -> '.join(path)]))
(ev/'proof-paths.tsv').write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
(ev/'reachability.json').write_text(json.dumps(counts,indent=2)+'\n',encoding='utf8',newline='\n')
print(f"{len(keys)} entry points, {len(out)-1} audited project paths")
