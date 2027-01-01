"""Reconcile source names and compiled public declarations. No theorem list is trusted."""
from collections import defaultdict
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
    if not name.startswith('Nonlinear.'):
        raise ValueError(f'Unexpected name {name}')
    public[module].add(name)

roots = {}
for src in sorted((proof/'Nonlinear').glob('*.lean')):
    module = 'Nonlinear.'+src.stem
    text = src.read_text(encoding='utf-8-sig')
    # Resolve exact source names. A proposition-valued structure projection
    # can have the same suffix as an explicit theorem in another namespace.
    pattern = r'^(?:@\[[^\n]*?\]\s*)?(?:theorem|lemma)\s+([^\s:({\[]+)'
    stack = []
    expected = []
    for line in text.splitlines():
        ns = re.match(r'^namespace\s+(\S+)', line)
        end = re.match(r'^end\s+(\S+)', line)
        decl = re.match(pattern, line)
        if ns:
            stack.append(ns.group(1))
        if end:
            if not stack or stack.pop() != end.group(1):
                raise ValueError(f'Check namespace syntax in {module}: {line}')
        if decl:
            name = '.'.join(stack+[decl.group(1)])
            if name in roots:
                raise RuntimeError(f'Duplicate {name}')
            if name not in public[module]:
                raise RuntimeError(f'{module} missing compiled theorem {name}')
            roots[name] = module
            expected.append(name)
        elif re.search(r'^\s*(?:@\[[^\n]*?\]\s*)?(?:public\s+)?(?:theorem|lemma)\s+',line):
            raise ValueError('Check declaration syntax in '+module+': '+line)
    if stack:
        raise ValueError('Unclosed namespace in '+module)
    if not expected and module not in ('Nonlinear.TrapBase','Nonlinear.BanDefs','Nonlinear.TidalBase'):
        raise ValueError('Check expected declarations in '+module)

def write(file,s):
    file.write_text(s,encoding='utf8',newline='\n')

names = sorted(roots)
write(ev/'entry-points.tsv',''.join(f'{name}\t{roots[name]}\n' for name in names))
write(base/'audit/roots.txt',''.join(f'{name}\n' for name in names))
write(base/'audit/Axioms.lean','import Nonlinear\n\n'+''.join(
    f'#print axioms {name}\n' for name in names))
print(f'Reconciled {len(roots)} named theorems with their declaring modules.')
