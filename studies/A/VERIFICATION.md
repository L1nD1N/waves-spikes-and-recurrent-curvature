# Reproduction and audit

The proof scope is specified in [Section 8.1 of the paper](paper/paper.pdf) and the [formal proof map](docs/PROOF_MAP.md). The machine checks start with explicit normalized systems. Neither the number of declarations nor checker acceptance establishes originality or the physical interpretation.

## Recorded checks

| Stage | Observed result | Evidence |
|---|---|---|
| Inputs | Lean 4.36.0, Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and eight other pinned packages. All nine dependency checkouts match. | [Version](evidence/version.log), [lock file](Proof/lake-manifest.json), [pin check](evidence/pins.json) |
| Project build | All 165 project modules, including the umbrella. Initially absent project build directory. Lake reported 6,152 jobs including dependencies. | [Command and times](evidence/build.json), [log](evidence/build.log) |
| Statement contract | 43 type queries, 20 definition displays and four independent consumer examples. These check the order of quantifiers, weights, sign conventions, entrance data and use of a common interior experiment. | [Source](audit/Contract.lean), [elaboration](evidence/contract.log) |
| Source coverage | 1,190 explicitly named public theorems and lemmas reconciled against the compiled environment, each with a declaring module. | [Inventory](audit/Inventory.lean), [module assignments](evidence/entry-points.tsv), [list](audit/roots.txt) |
| Axioms | One query per listed theorem. The union is exactly `propext`, `Classical.choice` and `Quot.sound`. | [Queries](audit/Axioms.lean), [results](evidence/axioms.log) |
| Empty-environment replay | 50,954 declarations in the transitive closure accepted and matched by the Lean kernel. | [Replay program](audit/Replay.lean), [log](evidence/replay.log) |
| Independent checker | Lean export from 130 covering roots, 414,318,019 bytes. All 1,190 named theorem records and their proof fields were found. Nanoda returned 0. | [Report, times, hashes and exit codes](evidence/verification.json), [silent success log](evidence/nanoda.log) |
| Dependencies | 244 project import edges, 221,482 direct constant-use records, 4,238 paths from 15 selected entries. | [Imports](evidence/modules.dot), [direct uses](evidence/direct-uses.tsv), [paths](evidence/proof-paths.tsv), [counts](evidence/reachability.json) |
| Cross-checks | Full electric and magnetic polynomial identities, independent numerical interior propagation and a coordinate-metric curvature calculation. | [Run metadata](evidence/checks.json), [polynomials](evidence/derive_curvature.log), [interior](evidence/check_interior.log), [metric](evidence/check_weyl_metric.log) |
| Repeat run | Separate source extraction on the same host, fresh project artifacts, repeated root inventory, replay, independent export check and computations. | [Comparison](evidence/reproduction.json) |

The two runs reuse public dependency checkouts and their compiled caches. The project artifacts were generated in separate directories. The compiler and the entire dependency tree were not rebuilt from source. The export SHA-256 is `2b5f6a497adba006202002b67359f571ddcb1b19920db131cc20010d772121e1`. The large intermediate export is regenerated on demand.

## Reproduce the formal checks

Use a fresh extraction. Python 3.10 or later, Git, Elan, the pinned Lean toolchain and sufficient space for Mathlib, its cache and a temporary export are required. The formal scripts use the Python standard library. The recorded host ran Lean on x86-64 Windows. Dependency downloads may require network access.

```sh
python -B scripts/check_bundle.py
cd Proof
lake exe cache get
cd ..
python -B scripts/build.py
python -B scripts/modules.py
python -B scripts/roots.py
python -B scripts/verify.py --external
python -B scripts/paths.py
python -B scripts/check_bundle.py --after-build
```

- Run the initial integrity check before modifying generated files. The manifest covers every distributed file except itself. The after-build check allows new evidence logs and timings and still checks all frozen sources and result counts.
- The build uses four Lean threads by default. Set `LEAN_NUM_THREADS=3` for the recorded build configuration. The build driver checks dependency revisions, tracked changes and nonignored untracked Lean files. The audit runs separately with one Lean thread.
- The full command expects `leanexport` and `nanoda_bin` in the same directory as the executable selected by `elan which lean` inside `Proof`. The export reader expects NDJSON format 3.1.0. Without those tools, omit `--external` to run the contract, axiom checks and Lean kernel replay. The full after-build check requires the external run.
- For a same-host repetition, run the sequence in a second fresh directory. In both directories run the experiments below. Then run `python -B scripts/compare.py PATH_TO_SECOND_COPY` in the first. This comparison checks identical sources, theorem lists, export and selected logs. Build times and durations are recorded separately. Binary identity across different platforms is not presumed.

## What the proof check covers

[roots.py](scripts/roots.py) scans explicit declarations following the formatting convention of this tree. It checks the source names against compiled public theorems by module and generates the queries. Private lemmas, generated equation lemmas and external dependencies used by these theorems enter through the transitive closure. The number of roots counts explicit public names only.

[verify.py](scripts/verify.py) checks for missing artifacts and prohibited declarations. It validates one axiom report per public name, verifies dependency revisions and checks that the 173 formal input files are unchanged during the run. [Replay.lean](audit/Replay.lean) rejects unsafe and partial dependencies and all axioms outside the three listed above. It reconstructs the closure in an empty Lean kernel environment. Primitive quotient declarations are created by the kernel itself. Every replayed declaration is compared with the original.

Nanoda checks the separate export with hard failure enabled for unpermitted axioms. The driver validates coverage by looking for actual theorem declarations carrying proof values, not just mentions of identifiers. Success is silent for the recorded binary. Its zero exit code and the hash of the empty output are recorded explicitly. [paths.py](scripts/paths.py) verifies selected dependencies and lists a shortest project path per reachable public theorem. The direct-use table lists edges leaving project declarations. The replay itself includes external dependencies.

The contract imports the library as a consumer. It reuses project definitions of the equations, cuts and frames. No proof file imports the contract or any audit program. Checking that these definitions model the physical question still requires geometric reasoning.

## Computational checks and paper

Use an isolated Python environment. The recorded versions are pinned in [checks/requirements.txt](checks/requirements.txt).

```sh
python -m pip install -r checks/requirements.txt
python -B scripts/checks.py
python -B scripts/figure.py
cd paper
tectonic --untrusted paper.tex
```

The symbolic script compares all 18 entries of the spatial Gauss and Codazzi matrices with the compact expressions. The interior script independently integrates the Hubble and tilted areal descriptions, monitors the constraints and compares the gauges and transfer matrices. The curvature script varies the coordinate metric and checks the signed signals with high precision. Finite tests do not establish asymptotic statements.

The figure is drawn from the limiting formulas. The manuscript was typeset with Tectonic 0.17.0, cached resources, `SOURCE_DATE_EPOCH=1798675200` and `PYTHONHASHSEED=0`. The local font configuration utility reported that its default configuration was unavailable. The engine finished successfully, fonts were embedded and the 29-page output was visually inspected. The TeX log contained no missing characters, undefined references or overfull boxes.
