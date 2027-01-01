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
    if b.startswith(("Transition.","Repeated.","Bianchi","_private.Transition.","_private.Repeated.","_private.Bianchi")):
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
    'pointwise_instability': ['repeated_instability', 'Returns.at_events', 'Physical.event',
        'Expands.real_point', 'point_volume', 'large_minor', 'param_volume', 'point_sublevel',
        'slab_volume', 'ae_point_fourth', 'point_growth', 'event_det', 'Returns.augmented',
        'travel_volume', 'horizon', 'realization', 'pairReadout_eq'],
    'repeated_instability': ['Returns.augmented', 'Returns.signals', 'returns', 'horizon',
        'Returns.measured', 'Returns.relational', 'realization', 'travel_volume',
        'fixedReadout_eq', 'pairReadout_eq', 'horizon_decay', 'ae_all_fourth_pow',
        'generator_trace', 'primitive_deriv', 'shape_deriv'],
    'single_wave': ['returns','horizon','realization','restored','Returns.signals','raw_deriv',
        'Returns.measured','Returns.relational','measured_volume','relMeasured_volume',
        'det_deriv','generator_trace','ae_all_fourth_pow','ae_tendsto_mulVec',
        'fixedReadout_eq','pairReadout_eq','primitive_deriv','shape_deriv','travel_deriv'],
    'Returns.one_channel': ['direction_row','relMeasured_volume'],
    'two_passages': ['transfer_mul','relTransfer_mul'],
    'finite_passages': ['fund_prod','travel_volume'],
    'partition_chi': ['transfer_volume'], 'partition_pair': ['relTransfer_volume'],
    'horizon': ['horizon_decay'],
}
out = ['entry\\tdependency\\tedges\\tshortest_project_path']
counts = {}
for k,required in keys.items():
    entry = 'Repeated.'+k
    if entry not in roots:
        raise RuntimeError(entry+' missing')
    paths = shortest(entry)
    for req in required:
        if 'Repeated.'+req not in paths:
            raise RuntimeError(f"No recorded path from {entry} to {req}")
    if k in ('pointwise_instability','repeated_instability'):
        for name in ('Bianchi51.typical_attractor','Bianchi32.Occ.pick_time'):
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

