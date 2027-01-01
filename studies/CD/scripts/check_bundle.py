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
for needed in ("Proof/Nonlinear.lean", "audit/Contract.lean", "paper/paper.tex",
               "paper/paper.pdf", "pulse/pulse.pdf", "pulse/pulse.tex", "docs/VACUUM_COLLAPSE_REVIEW.md", "scripts/verify.py", "docs/PROOF_MAP.md", "LICENSE"):
    require(needed in manifest, "missing " + needed)

source = set()
for pattern in ("Proof/*.lean", "Proof/[BTRN]*/*.lean", "audit/*.lean", "audit/roots.txt",
                "Proof/lean-toolchain", "Proof/lakefile.toml", "Proof/lake-manifest.json"):
    source.update(p.relative_to(base).as_posix() for p in base.glob(pattern))
report = record("verification.json")
require(len(source) == 467 and source == set(report["sources"]), "formal input coverage")
for name in source:
    require(report["sources"][name] == manifest[name] == digest(base / name), "proof source " + name)
roots = read(base / "audit/roots.txt").splitlines()
require(roots == sorted(set(roots)) == report["roots"] and len(roots) == 407,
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
match = re.search(r"roots (\d+), transitive closure (\d+)", read(ev / "replay.log"))
require(match and int(match[1]) == len(roots) and int(match[2]) > len(roots)
        and f"PASS: empty kernel accepted and matched {match[2]} declarations" in read(ev / "replay.log"),
        "kernel replay")
require(report["export"]["theorem_records_verified"] == len(roots)
        and report["export"]["bytes"] > 0, "external record coverage")
require(len(record("reachability.json")) == 16, "dependency paths")
direct = {}
for line in read(ev / "direct-uses.tsv").splitlines():
    a,b = line.split("\t")
    direct.setdefault(a,set()).add(b)
require(set(roots) <= set(direct), "missing root dependency records")
for line in read(ev / "proof-paths.tsv").splitlines()[1:]:
    a,b,nodes,path=line.split("\t")
    steps=path.split(" -> ")
    require(len(steps)==int(nodes)+1 and steps[0]==a and steps[-1]==b, "path endpoints")
    require(all(v in direct[u] for u,v in zip(steps,steps[1:])), "recorded path")
upstream = record("upstream.json")
require(len(upstream) == 389 and all(k in source and report["sources"][k] == v
        for k, v in upstream.items()), "upstream inventory")
require(record("profile.json")["profile"]["values"] == [[-1,-12,-102],[0,210,0],[1,-12,102]],
        "profile colors")
require(record("profile.json")["pulse"]["at_three"] == [1584,19296,-8928], "curvature derivatives")
require(record("profile.json")["wall"]["capture_wedge"] == -96, "capture wedge")
if not after:
    typeset = record("manuscripts.json")
    for d, length in [("paper",31),("pulse",41)]:
        m = typeset[d]
        require(m["match"] and m["pages"] == len(m["page_rgb_sha256"]) == length and
                m["pdf_sha256"] == digest(base/d/(d+".pdf")) and m["embedded_fonts"] > 0,
                "typeset report "+d)
    ctl = record("controls.json")
    require(ctl["original"]["exit"] == 0 and
            ctl["proof_replaced_by_its_statement"]["exit"] != 0 and
            ctl["choice_disallowed"]["exit"] != 0 and
            ctl["choice_disallowed"]["export_sha256"] == ctl["original"]["export_sha256"] and
            ctl["proof_replaced_by_its_statement"]["export_sha256"] != ctl["original"]["export_sha256"],
            "external control record")
    repeat = record("reproduction.json")
    require(repeat["external_export"] == report["export"] and
            repeat["named_theorems_identical"] == len(roots) and
            repeat["formal_inputs_identical"] == len(source), "repeat verification")
    for item in repeat["builds"]:
        require(item["exit"]==0 and item["project_build_initially_absent"], "clean build")
    for path,sha in repeat["evidence_identical"].items():
        require(digest(ev/path)==sha,path)
experiments = record("checks.json")
for key in ("profile",):
    data = experiments[key]
    require(data["exit"] == 0 and data["source_sha256"] == digest(base / "checks" / (key + ".py"))
            and data["log_sha256"] == digest(ev / (key + ".json")), key)
print(f"Verified {len(source)} formal inputs and evidence for {len(roots)} named theorems.")
print("Source and result checks passed." if after else
      f"All {len(manifest)} listed files passed SHA-256 verification.")
