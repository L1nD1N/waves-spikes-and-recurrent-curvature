"""Verify the frozen release or the evidence regenerated from its sources."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import re

base = Path(__file__).resolve().parents[1]
ev = base / "evidence"
options = argparse.ArgumentParser(description=__doc__)
options.add_argument("--after-build", action="store_true",
                     help="allow replacement of generated evidence, still check sources and results")
after = options.parse_args().after_build


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8-sig")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def record(path):
    return json.loads(read(ev / path))


manifest = {}
for line in read(base / "SHA256SUMS").splitlines():
    sha, rel = line.split("  ", 1)
    p = PurePosixPath(rel)
    require(not p.is_absolute() and ".." not in p.parts and ":" not in rel
            and "\\" not in rel and str(p) == rel, "invalid manifest path")
    require(rel not in manifest and re.fullmatch("[0-9a-f]{64}", sha), rel)
    manifest[rel] = sha
    if not (after and rel.startswith("evidence/")):
        require(digest(base / rel) == sha, "checksum mismatch " + rel)
for needed in ("Proof/Repeated.lean", "audit/Contract.lean", "paper/paper.tex",
               "paper/paper.pdf", "scripts/verify.py", "docs/PROOF_MAP.md", "LICENSE"):
    require(needed in manifest, "missing " + needed)

source = set()
for pattern in ("Proof/*.lean", "Proof/[BTR]*/*.lean", "audit/*.lean", "audit/roots.txt",
                "Proof/lean-toolchain", "Proof/lakefile.toml", "Proof/lake-manifest.json"):
    source.update(p.relative_to(base).as_posix() for p in base.glob(pattern))
report = record("verification.json")
require(len(source) == 311 and source == set(report["sources"]), "formal input coverage")
for name in source:
    require(report["sources"][name] == manifest[name] == digest(base / name), "proof source " + name)
roots = read(base / "audit/roots.txt").splitlines()
require(roots == sorted(set(roots)) == report["roots"] and len(roots) == 145,
        "public theorem inventory")
entries = [s.split("\t")[0] for s in read(ev / "entry-points.tsv").splitlines()]
require(entries == roots, "source attribution")
queries = re.findall(r"^#print axioms (.+)$", read(base / "audit/Axioms.lean"), flags=re.M)
require(queries == roots, "axiom query coverage")
require(record("build.json")["exit"] == 0, "project build")
pins = record("pins.json")
deps = json.loads(read(base / "Proof/lake-manifest.json"))["packages"]
require(len(pins) == len(deps) == 9 and all(
    p["package"] == dep["name"] and p["rev"] == dep["rev"] and p["matches_manifest"]
    and p["tracked_changes"] == p["untracked_nonignored_lean_files"] == 0
    for p, dep in zip(pins, deps)), "dependency checkout audit")
require(report["dependency_pins_verified"], "missing pin verification")
for name in ("version", "contract", "axioms", "replay", "nanoda"):
    require(report[name]["exit"] == 0 and
            report[name]["sha256"] == digest(ev / (name + ".log")), name)
require("PASS: empty kernel accepted and matched 54167 declarations" in read(ev / "replay.log"),
        "kernel replay")
require(report["export"]["theorem_records_verified"] == len(roots)
        and report["export"]["bytes"] > 0, "external record coverage")
require(len(record("reachability.json")) == 9, "dependency paths")
require(len(read(ev / "proof-paths.tsv").splitlines()) == 562, "proof path count")
require(len(read(ev / "direct-uses.tsv").splitlines()) == 165302, "direct references")
upstream = record("upstream.json")
require(len(upstream) == 258 and all(k in source and report["sources"][k] == v
        for k, v in upstream.items()), "upstream inventory")
require(record("transport.json")["max_error"] < 1e-6, "finite-cut diagnostic")
experiments = record("checks.json")
for key in ("transport",):
    data = experiments[key]
    require(data["exit"] == 0 and data["source_sha256"] == digest(base / "checks" / (key + ".py"))
            and data["log_sha256"] == digest(ev / (key + ".json")), key)
print(f"Verified {len(source)} formal inputs and evidence for {len(roots)} named theorems.")
print("Source and result checks passed." if after else
      f"All {len(manifest)} listed files passed SHA-256 verification.")
