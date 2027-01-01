"""Reconcile source names and compiled public declarations. No theorem list is trusted."""
from collections import Counter, defaultdict
from pathlib import Path
import re, subprocess, os

base = Path(__file__).resolve().parents[1]
proof = base/'Proof'
ev = base/'evidence'
ev.mkdir(exist_ok=True)
cmd = ['lake','env','lean','-j1','--run','../audit/Inventory.lean']
p = subprocess.run(cmd,cwd=proof,env=dict(os.environ,LEAN_NUM_THREADS='1'),
                   stdout=subprocess.PIPE,check=True)
public = defaultdict(set)
for line in p.stdout.decode('utf-8-sig').splitlines():
    name, module = line.split('\t')
    if not name.startswith('Repeated.'):
        raise ValueError(f'Unexpected name {name}')
    public[module].add(name)

roots = {}
for src in sorted((proof/'Repeated').glob('*.lean')):
    module = 'Repeated.'+src.stem
    text = src.read_text(encoding='utf-8-sig')
    # Every explicit theorem in this release is a single named declaration.
    pattern = r'^(?:@\[[^\n]*?\]\s*)?(?:theorem|lemma)\s+([^\s:({\[]+)'
    expected = Counter(re.findall(pattern,text,flags=re.M))
    if not expected and module not in ('Repeated.Base','Repeated.RealBase'):
        raise ValueError('Check expected declarations in '+module)
    for short, count in expected.items():
        matches = [de for de in public[module] if de.endswith('.'+short)]
        if len(matches) != count:
            raise RuntimeError(f'{module} {short} expected {count}, compiled {matches}')
        for name in matches:
            if name in roots:
                raise RuntimeError(f'Duplicate {name}')
            roots[name] = module

def write(file,s):
    file.write_text(s,encoding='utf8',newline='\n')

names = sorted(roots)
write(ev/'entry-points.tsv',''.join(f'{name}\t{roots[name]}\n' for name in names))
write(base/'audit/roots.txt',''.join(f'{name}\n' for name in names))
write(base/'audit/Axioms.lean','import Repeated\n\n'+''.join(
    f'#print axioms {name}\n' for name in names))
print(f'Reconciled {len(roots)} named theorems with their declaring modules.')
