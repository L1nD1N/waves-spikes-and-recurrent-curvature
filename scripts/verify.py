"""Verify the frozen sources. Run after lake build in Proof.
With --external, also export and check the same named roots with nanoda.
Needs Git, Elan, the pinned Lean installation and Python 3.10+ (standard library).
"""
from pathlib import Path
import sys, os, re, json, hashlib, subprocess, time, tempfile, argparse
base=Path(__file__).resolve().parents[1]
proof=base/'Proof'
log=base/'evidence'
log.mkdir(exist_ok=True)
roots=(base/'audit/roots.txt').read_text(encoding='utf8').split()
if not roots or len(roots)!=len(set(roots)): raise ValueError('bad roots')
toolbin=Path(subprocess.check_output(['elan','which','lean'],cwd=proof,text=True).strip()).parent
def exe(name):return str(toolbin/(name+('.exe' if os.name=='nt' else '')))
def digest(f):
    with open(f,'rb') as h:
        d=hashlib.sha256()
        for b in iter(lambda:h.read(1<<20),b''):d.update(b)
        return d.hexdigest()
manifest=json.loads((proof/'lake-manifest.json').read_bytes())
paths=[proof/'.lake/build/lib/lean']
for pkg in manifest['packages']:
    dep=proof/'.lake/packages'/pkg['name']
    rev=subprocess.check_output(['git','-C',str(dep),'rev-parse','HEAD'],text=True).strip()
    if rev!=pkg['rev']:raise RuntimeError('wrong revision '+pkg['name'])
    paths.append(dep/'.lake/build/lib/lean')
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in paths),
         LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
src=[*sorted(proof.glob('*.lean')), *sorted(proof.glob('[BTRN]*/*.lean'))]
sources=[*src,proof/'lean-toolchain',proof/'lakefile.toml',proof/'lake-manifest.json',
         *sorted((base/'audit').glob('*.*'))]
def snapshot():
    return {q.relative_to(base).as_posix():digest(q) for q in sources}
def validate():
    for path in src:
        body=path.read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial\s+def)\b',body):
            raise RuntimeError('unexpected keyword in '+path.name)
        if not (paths[0]/path.relative_to(proof).with_suffix('.olean')).is_file():
            raise RuntimeError('build missing: '+path.name)
def run(name,cmd):
    print(name,flush=True)
    s=time.monotonic()
    with (log/(name+'.log')).open('wb') as out:
        r=subprocess.run(cmd,cwd=proof,env=env,stdout=out,stderr=subprocess.STDOUT)
    stats[name]=dict(exit=r.returncode,seconds=round(time.monotonic()-s,3),sha256=digest(log/(name+'.log')))
    if r.returncode:raise RuntimeError('see '+name+'.log: '+str(r.returncode))
    return (log/(name+'.log')).read_text(encoding='utf8')
def check():
    run('version',[exe('lean'),'--version'])
    run('contract',[exe('lean'),'-s65536','../audit/Contract.lean'])
    out=run('axioms',[exe('lean'),'-s65536','../audit/Axioms.lean'])
    lines=re.findall(r"'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    if len(lines)!=len(roots) or {n for n,_ in lines}!=set(roots): raise RuntimeError('incomplete axiom coverage')
    for n,uses in lines:
        if set(filter(None,re.split(r',\s*',uses)))-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('invalid axiom: '+n)
    out=run('replay',[exe('lean'),'-j1','-s65536','--run','../audit/Replay.lean',
                      '../audit/roots.txt','../evidence/direct-uses.tsv'])
    if 'PASS: empty kernel accepted and matched' not in out:
        raise RuntimeError('replay missing')
    graph=log/'direct-uses.tsv'
    graph.write_text(''.join(sorted(graph.read_text(encoding='utf8').splitlines(True))),
                     encoding='utf8',newline='\n')
    print(out,flush=True)
def export_cover():
    """Limit the command length on Windows. The export is checked for every
    actual theorem record separately, so a missing path is never presumed."""
    edges={}
    for line in (log/'direct-uses.tsv').read_text(encoding='utf8').splitlines():
        a,b=line.split('\t')
        edges.setdefault(a,set()).add(b)
    def reach(stack):
        seen=set()
        while stack:
            a=stack.pop()
            if a in seen:continue
            seen.add(a)
            stack.extend(edges.get(a,()))
        return seen
    below=reach([b for a in roots for b in edges.get(a,())])
    starters=[a for a in roots if a not in below]
    covered=reach(starters.copy())
    starters += [a for a in roots if a not in covered]
    assert set(roots).issubset(reach(starters.copy()))
    return starters

def check_export(path):
    """Read declaration records, not expression references, from lean4export
    3.1 NDJSON. Only non-numeric name components occur in the public roots."""
    names={0:''}
    wanted=set(roots)
    found=set()
    with path.open('rb') as src:
        head=json.loads(next(src))['meta']
        if head['format']['version']!='3.1.0':
            raise RuntimeError('Unexpected export format')
        for line in src:
            if line.startswith(b'{"in":'):
                node=json.loads(line)
                if 'str' in node:
                    part=node['str']
                    prefix=names.get(part['pre'])
                    if prefix is not None:
                        if prefix or part['str'] in ('Nonlinear','Common','Repeated','Transition'):
                            names[node['in']]=prefix+'.'+part['str'] if prefix else part['str']
            elif line.startswith(b'{"thm":'):
                thm=json.loads(line)['thm']
                name=names.get(thm['name'])
                if name in wanted:
                    if name in found or 'value' not in thm:
                        raise RuntimeError('malformed theorem '+name)
                    found.add(name)
    if found!=wanted:
        raise RuntimeError('missing exported theorem records '+str(sorted(wanted-found)[:20]))
    return len(found)

def external():
    # Include the primitive declarations expected by the Lean 4.36 checkers.
    extra='''Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
    Quot Quot.mk Quot.ind Quot.lift propext Classical.choice Quot.sound'''.split()
    with tempfile.TemporaryDirectory(prefix='vacuum-collection-export-') as folder:
        nd=Path(folder)/'closure.ndjson'
        cfg=Path(folder)/'check.json'
        starters=export_cover()
        print('exporting from',len(starters),'entry points',flush=True)
        with nd.open('wb') as out:
            subprocess.run([exe('leanexport'),'Common','--',*starters,*extra],
                           cwd=proof,env=env,stdout=out,check=True)
        present=check_export(nd)
        stats['export']=dict(bytes=nd.stat().st_size,sha256=digest(nd),
                             entry_points=len(starters),theorem_records_verified=present)
        print(stats['export'],flush=True)
        cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(nd),num_threads=1,
            permitted_axioms=['propext','Classical.choice','Quot.sound'],
            unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True)),
            encoding='utf8')
        run('nanoda',[exe('nanoda_bin'),str(cfg)])
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--external',action='store_true')
    args.add_argument('--external-only',action='store_true')
    a=args.parse_args()
    validate()
    initial=snapshot()
    stats={'sources':initial,'roots':roots,'dependency_pins_verified':True}
    if not a.external_only:check()
    if a.external or a.external_only:external()
    if snapshot()!=initial:raise RuntimeError('files changed during audit')
    (log/('external.json' if a.external_only else 'verification.json')).write_text(
        json.dumps(stats,indent=2)+'\n',encoding='utf8',newline='\n')
    print('verification passed',flush=True)
