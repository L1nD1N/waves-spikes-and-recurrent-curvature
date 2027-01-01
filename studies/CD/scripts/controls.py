"""Sanity checks of the external checker on a disposable standard-library export.

Never modifies a project file or the export used for the project audit.
"""
from pathlib import Path
import tempfile, hashlib, subprocess, json, os

base = Path(__file__).resolve().parents[1]
proof = base / "Proof"
tool = Path(subprocess.check_output(["elan", "which", "lean"], cwd=proof, text=True).strip()).parent
def exe(name):
    return str(tool / (name + (".exe" if os.name == "nt" else "")))

names = """Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
Quot Quot.mk Quot.ind Quot.lift propext Classical.choice Quot.sound Eq.symm Eq.trans""".split()
data = subprocess.check_output([exe("leanexport"), "Init", "--", *names], cwd=proof)
rows = data.splitlines(keepends=True)
table = {0: ""}
found = 0
for index, row in enumerate(rows):
    if row.startswith(b'{"in":'):
        j = json.loads(row)
        if "str" in j and j["str"]["pre"] in table:
            pre = table[j["str"]["pre"]]
            table[j["in"]] = (pre+"." if pre else "") + j["str"]["str"]
    if row.startswith(b'{"thm":'):
        record = json.loads(row)
        decl = record["thm"]
        if table.get(decl["name"]) == "Eq.symm":
            found += 1
            decl["value"] = decl["type"]
            rows[index] = (json.dumps(record, separators=(",",":")) + "\n").encode()
if found != 1:
    raise RuntimeError("expected one theorem record for Eq.symm")

out = dict(scope="Small Init control only. No project export is modified.")
with tempfile.TemporaryDirectory(prefix="nanoda-control-") as work:
    nd, cfg = Path(work)/"small.ndjson", Path(work)/"check.json"
    allowed = ["propext", "Classical.choice", "Quot.sound"]
    for key, raw, axioms in [
        ("original", data, allowed),
        ("proof_replaced_by_its_statement", b"".join(rows), allowed),
        ("choice_disallowed", data, ["propext","Quot.sound"])
    ]:
        nd.write_bytes(raw)
        cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(nd),num_threads=1,
            permitted_axioms=axioms,unpermitted_axiom_hard_error=True,
            nat_extension=True,string_extension=True)), encoding="utf-8")
        run = subprocess.run([exe("nanoda_bin"),str(cfg)], cwd=work, capture_output=True)
        log = (run.stdout + run.stderr).decode("utf-8", "replace")
        print(key, run.returncode, log[:400], flush=True)
        if (key == "original") != (run.returncode == 0):
            raise RuntimeError("control failed: " + key)
        marker = {"original":"", "proof_replaced_by_its_statement":"self.def_eq(u, v)",
                  "choice_disallowed":'unpermitted axiom "Classical.choice"'}[key]
        if marker not in log:
            raise RuntimeError("unexpected failure mode: "+key)
        out[key] = dict(exit=run.returncode,export_sha256=hashlib.sha256(raw).hexdigest(),
                        diagnostic_fragment=marker)
(base/"evidence"/"controls.json").write_text(json.dumps(out,indent=2)+"\n", encoding="utf8",newline="\n")
