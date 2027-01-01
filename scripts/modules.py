"""Write the project import graph. The arrow points to the imported module."""
from pathlib import Path
import re

base = Path(__file__).resolve().parents[1]
proof = base/'Proof'
src = [*proof.glob('*.lean'), *proof.glob('[BTRN]*/*.lean')]
names = {'.'.join(f.relative_to(proof).with_suffix('').parts):f for f in src}
edges = {m:set() for m in names}
for name, path in names.items():
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        imp = re.fullmatch(r'(?:(?:public|meta) )*import ((?:Common|Transition|Nonlinear|Repeated|Bianchi)[\w.]*)', line.strip())
        if imp:
            other = imp.group(1)
            if other not in names:
                raise ValueError(f"{name} imports a missing module {other}")
            edges[name].add(other)
        elif re.search(r'\bimport\b.*\bNonlinear', line):
            raise ValueError("Check import syntax: "+line)
seen = set()
pending = set()
def visit(m):
    if m in pending:
        raise ValueError('import cycle through '+m)
    if m in seen:
        return
    pending.add(m)
    for n in edges[m]:
        visit(n)
    pending.remove(m)
    seen.add(m)
visit("Common")
if seen != set(names):
    raise ValueError(f'Unreached modules: {set(names)-seen}')
out = ['digraph project {','  rankdir="LR";',
       '  node [shape=box,style="filled,rounded",fontname="Helvetica",fontsize=10];',
       '  edge [color="#728596",arrowsize=.6];']
for m in sorted(names):
    fill = '#CFEFE8' if m.startswith(('Nonlinear','Common')) else '#E9EFF6'
    out.append(f'  "{m}" [fillcolor="{fill}"];')
for m in sorted(edges):
    out += [f'  "{m}" -> "{n}";' for n in sorted(edges[m])]
out.append('}')
(base/'evidence/modules.dot').write_text('\n'.join(out)+'\n',encoding='utf8',newline='\n')
print(f"{len(seen)} modules, {sum(map(len,edges.values()))} import edges")
