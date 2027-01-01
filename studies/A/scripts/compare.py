"""Compare two independently rebuilt proof and experiment directories."""
import hashlib
import json
from pathlib import Path
import sys

first = Path(__file__).resolve().parents[1]
other = Path(sys.argv[1]).resolve()
if first == other:
    raise ValueError("use a separate extraction")


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(root, rel):
    return json.loads((root / "evidence" / rel).read_text(encoding="utf-8-sig"))


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


a, b = [read(root, "verification.json") for root in (first, other)]
builds = [read(root, "build.json") for root in (first, other)]
for data in builds:
    require(data["exit"] == 0 and data["project_build_initially_absent"], "require clean project builds")
require(a["sources"] == b["sources"], "formal inputs differed")
for f, sha in a["sources"].items():
    require(digest(first / f) == digest(other / f) == sha, f)
require(a["roots"] == b["roots"], "named declarations differed")
require(a["export"] == b["export"], "export differed on this host")
for r in (a, b):
    require(r["dependency_pins_verified"], "pins")
    require(r["export"]["theorem_records_verified"] == len(r["roots"]), "export coverage")
    for step in ("version", "contract", "axioms", "replay", "nanoda"):
        require(r[step]["exit"] == 0, step)
drivers = ["build", "modules", "roots", "verify", "paths", "checks"]
for driver in drivers:
    f = "scripts/" + driver + ".py"
    require(digest(first / f) == digest(other / f), f)
files = ["pins.json", "version.log", "contract.log", "axioms.log", "replay.log",
         "modules.dot", "direct-uses.tsv", "entry-points.tsv", "proof-paths.tsv",
         "reachability.json", "nanoda.log"]
tests = ["derive_curvature", "check_interior", "check_weyl_metric"]
for name in tests:
    for root in (first, other):
        d = read(root, "checks.json")[name]
        require(d["exit"] == 0 and d["source_sha256"] == digest(root / "checks" / (name + ".py"))
                and d["log_sha256"] == digest(root / "evidence" / (name + ".log")), name)
    require(digest(first / "checks" / (name + ".py")) == digest(other / "checks" / (name + ".py")), name)
    files.append(name + ".log")
identical = {}
for rel in files:
    sha = digest(first / "evidence" / rel)
    require(sha == digest(other / "evidence" / rel), rel)
    identical[rel] = sha
report = dict(scope="Separate source extractions on one host. Shared pinned external packages. "
                    "No project build products shared.",
              builds=builds, formal_inputs_identical=len(a["sources"]),
              drivers_identical=drivers, named_theorems_identical=len(a["roots"]),
              external_export=a["export"], evidence_identical=identical,
              repeat_verification={k:v for k,v in b.items() if k not in ("sources","roots")},
              repeat_experiments=read(other,"checks.json"))
(first / "evidence" / "reproduction.json").write_text(json.dumps(report,indent=2)+"\n",
                                                     encoding="utf8",newline="\n")
print("Confirmed two clean builds,",len(a["sources"]),"formal inputs,",len(a["roots"]),
      "theorems, identical export and",len(files),"matching evidence files.")
