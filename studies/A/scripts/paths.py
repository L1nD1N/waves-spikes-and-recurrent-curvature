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
    if b.startswith(("Transition.","_private.Transition.")):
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

# Logical interfaces are separate declarations. A composition made by
# the manuscript (or in Contract.lean) need not be an edge in this graph.
keys = {
    'Areal.area_vacuum_of_initial_constraints': ['Areal.constraints_propagate'],
    'Uniform.exists_transfer_center': ['Uniform.taub_transfer_bound'],
    'Passage.one_transition': ['Joint.exists_basis', 'Passage.preserves',
        'Joint.uniform_weighted', 'Joint.uniform_crossover'],
    'Passage.along_returns': ['Passage.window_radius'],
    'Passage.Window.common_lift': ['Passage.restore_deriv','Passage.unphase',
        'Passage.read_deriv','Passage.matched_line','Passage.derivative_closed'],
    'Passage.leading_interior': ['Passage.one_transition','Passage.physical_leading'],
    'Passage.interior_counterexample': ['Passage.physical_third'],
    'Interior.one_transition': ['InteriorSeed.exists_seed'],
    'Interior.along_returns': [],
    'Curved.gauss_codazzi': ['Curved.Gauss.SpatialAt.electric_eq',
         'Curved.Gauss.SpatialAt.magnetic_eq'],
    'Curved.forms_complex': [],
    'Curved.geometric_variation': [],
    'Curved.one_transition': ['Curved.outcomes','Curved.wave_limit'],
    'Curved.along_returns': ['Curved.outcomes'],
    'Passage.experiment_lift': ['Passage.Window.lift'],
}
out = ['entry\\tdependency\\tedges\\tshortest_project_path']
counts = {}
for k,required in keys.items():
    entry = 'Transition.'+k
    if entry not in roots:
        raise RuntimeError(entry+' missing')
    paths = shortest(entry)
    for req in required:
        if 'Transition.'+req not in paths:
            raise RuntimeError(f"No recorded path from {entry} to {req}")
    counts[entry] = dict(project_nodes=len(paths),audit_roots=len(set(roots)&set(paths)))
    for name in sorted(set(roots)&set(paths)):
        path = paths[name]
        out.append('\t'.join([entry,name,str(len(path)-1),' -> '.join(path)]))
(ev/'proof-paths.tsv').write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
(ev/'reachability.json').write_text(json.dumps(counts,indent=2)+'\n',encoding='utf8',newline='\n')
print(f"{len(keys)} entry points, {len(out)-1} audited project paths")

