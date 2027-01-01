"""Build the Lean target and check the package revisions, including worktrees."""
from pathlib import Path
from datetime import datetime, timezone
import os, subprocess, json

base = Path(__file__).resolve().parents[1]
proof = base/'Proof'
ev = base/'evidence'
ev.mkdir(exist_ok=True)
manifest = json.loads((proof/'lake-manifest.json').read_bytes())
clean = not (proof/'.lake/build').exists()
command = ['lake','--no-ansi','build','Transition','Repeated','Nonlinear']
threads = os.getenv('LEAN_NUM_THREADS','4')
def now():
    return datetime.now(timezone.utc).isoformat()

def write(name,data):
    (ev/name).write_bytes((json.dumps(data,indent=2)+'\n').encode())

def package_status():
    packages=[]
    for p in manifest['packages']:
        dest=proof/'.lake/packages'/p['name']
        def git(*args):
            return subprocess.check_output(['git','-C',str(dest),*args],text=True).strip()
        head=git('rev-parse','HEAD')
        tracked=git('status','--porcelain=v1','--untracked-files=no').splitlines()
        extra=git('ls-files','--others','--exclude-standard','--','*.lean').splitlines()
        packages.append(dict(package=p['name'],rev=head,matches_manifest=head==p['rev'],
            tracked_changes=len(tracked),untracked_nonignored_lean_files=len(extra)))
        if head!=p['rev'] or tracked or extra:
            raise RuntimeError('Check dependency '+p['name'])
    return packages

result=dict(start_utc=now(),threads=int(threads),project_build_initially_absent=clean,
            command=' '.join(command))
if (proof/'.lake/packages/mathlib').exists():
    package_status()
with (ev/'union-build.log').open('wb') as out:
    r=subprocess.run(command,cwd=proof,env=dict(os.environ,LEAN_NUM_THREADS=threads),
        stdout=out,stderr=subprocess.STDOUT)
result.update(exit=r.returncode,end_utc=now())
write('union-build.json',result)
if r.returncode:
    raise RuntimeError('Build failed, see evidence/union-build.log')
write('pins.json',package_status())
print(result,flush=True)
