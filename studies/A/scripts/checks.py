"""Reproduce the symbolic and numerical checks. Requires checks/requirements.txt."""
from pathlib import Path
import platform
import importlib.metadata as meta
import hashlib
import json
import os
import subprocess
import sys
import time

base = Path(__file__).resolve().parents[1]
ev = base / "evidence"
ev.mkdir(exist_ok=True)
env = dict(os.environ, OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
versions = {p: meta.version(p) for p in ("numpy", "scipy", "mpmath", "sympy")}
results = dict(python=platform.python_version(), dependencies=versions)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

for name in ("derive_curvature", "check_interior", "check_weyl_metric"):
    src = base / "checks" / (name + ".py")
    log = ev / (name + ".log")
    start = time.monotonic()
    with log.open("wb") as stream:
        r = subprocess.run([sys.executable, "-X", "utf8", "-u", str(src)], cwd=base,
                           env=env, stdout=stream, stderr=subprocess.STDOUT)
    results[name] = dict(seconds=round(time.monotonic()-start, 3), exit=r.returncode,
                         source_sha256=digest(src), log_sha256=digest(log))
    print(name, results[name], flush=True)
    r.check_returncode()
(ev / "checks.json").write_text(json.dumps(results, indent=2)+"\n", encoding="utf8", newline="\n")

