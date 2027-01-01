# Verification record

For mathematical scope start with the [proof map](docs/PROOF_MAP.md). The principal formal entries are [`Nonlinear.dense_null`](Proof/Nonlinear/Density.lean), [`Nonlinear.physical_alternative`](Proof/Nonlinear/Physical.lean) and [`Nonlinear.nonlinear_alternative`](Proof/Nonlinear/Main.lean). The formal statements for the spike paper concern specified steps of its proofs.

## Recorded checks

| Test | Result on the recorded host | Evidence |
|---|---|---|
| Toolchain | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Windows x86-64 | [Pin](Proof/lean-toolchain), [version](evidence/version.log), [binary digests](evidence/tools.json) |
| Project builds | Two separate project trees, initially empty build directories, four and three Lean threads. Both completed the `Nonlinear` target. | [Primary run](evidence/build.json), [build output](evidence/build.log), [comparison](evidence/reproduction.json) |
| Project modules | 459 Lean modules, 389 unchanged historical sources and 70 in this work including the umbrella. All are reachable from `Nonlinear`. | [Import graph](evidence/modules.dot), [historical digests](evidence/upstream.json), [source comparison](evidence/upstream-comparison.json) |
| Package revisions | Nine Git checkouts matched their pinned commits. No tracked changes or nonignored untracked Lean sources were found in them. Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. | [Manifest](Proof/lake-manifest.json), [checkout records](evidence/pins.json) |
| Public statements | 407 explicit public theorems and lemmas in the new modules matched against their compiled names and declaring modules. | [Inventory](audit/Inventory.lean), [reconciliation](scripts/roots.py), [roots](audit/roots.txt), [module assignments](evidence/entry-points.tsv) |
| Consumer examples | A fixed deformation for the reference and approximants, and a negative reading followed by a positive reading at an arbitrary fixed group label. | [Code](audit/Contract.lean), [elaboration and types](evidence/contract.log) |
| Axioms | Each of the 407 queries reported precisely `propext`, `Classical.choice` and `Quot.sound`. | [Queries](audit/Axioms.lean), [per-theorem results](evidence/axioms.log) |
| Empty-environment replay | Lean's kernel accepted and matched all 55,653 declarations of the transitive closure. | [Replay program](audit/Replay.lean), [output](evidence/replay.log) |
| External checker | 46 covering roots plus required primitives, 492,264,940 exported bytes, all 407 theorem records found with proof fields. Nanoda exited with status zero on both copies. | [Primary record](evidence/verification.json), [second run](evidence/reproduction.json), [silent checker output](evidence/nanoda.log) |
| Checker controls | A separate small `Init` export was accepted. Substituting the statement of `Eq.symm` for its proof was rejected. Removing `Classical.choice` from the permitted list was rejected on the original control export. | [Test](scripts/controls.py), [record](evidence/controls.json) |
| Dependency graph | 660 project import edges and 358,851 outgoing references from project declarations in the proof closure. 982 selected paths from 16 entries, including the path of each entry to itself. | [References](evidence/direct-uses.tsv), [paths](evidence/proof-paths.tsv), [reachability](evidence/reachability.json) |
| Algebra | Symbolic curvature identities, moving profile, two Jacobian limits and pulse-center coefficients. No numerical tolerances. | [Script](checks/profile.py), [identities](evidence/profile.json), [run](evidence/checks.json) |
| Same-host reproduction | 467 identical formal inputs, six identical drivers, identical named roots and export, twelve identical result files. | [Comparison record](evidence/reproduction.json) |
| Manuscripts | Rebuilt LaTeX in a separate temporary directory. All 31 and 41 rendered pages agreed with the two supplied PDFs. Fonts embedded. | [Driver](scripts/manuscripts.py), [per-page hashes](evidence/manuscripts.json) |

Both proof exports had SHA-256 `3e72fd6ba3763a107e0f8a56444e68c1c4fe0ec135514dec9883b348335707bd`. The exports are regenerated in temporary storage. The two builds shared the installed toolchain and the external packages and their existing caches. No compiled project modules were shared. Neither a full compiler bootstrap nor a second hardware platform was used.

## Reproduce the proof checks

Use a fresh extraction. Python 3.10 or later, Git and Elan with the pinned Lean installation suffice for the formal drivers. The full audit expects `leanexport` and `nanoda_bin` alongside the executable resolved by `elan which lean` inside `Proof`. The exporter format is 3.1.0. The dependency checkouts and Mathlib cache require network access on a fresh machine. No sibling research directories are needed.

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

Run the integrity check before changing any supplied evidence. It verifies all listed files against `SHA256SUMS` and checks consistency of the reports. It does not rerun Lean. The final command permits regenerated evidence while still matching the frozen sources. The build driver defaults to four threads. Without `--external` the verification driver runs the consumer file, axiom checks and kernel replay alone. The complete result check requires an external run. For an optional control run use `python -B scripts/controls.py`. Two deliberate failures of small temporary tests are expected. The driver checks the diagnostics and exits successfully when both failures are as specified.

To reproduce the supplementary algebra, use a Python environment with the pinned [requirements](checks/requirements.txt).

```sh
python -m pip install -r checks/requirements.txt
python -B scripts/checks.py
```

For the same-host comparison, run the proof and algebra commands on two separate extractions, each with a fresh project build directory. Then run `python -B scripts/compare.py PATH_TO_SECOND_COPY` in the first. The comparison tests actual source hashes, compiler reports, the exported proof, the graphs and the algebra. Binary identity on a different platform is not assumed.

An optional historical comparison uses local Git repositories containing the indicated commits and the prior wave archive. The included historical source files suffice for the project build.

```sh
python -B scripts/compare_upstream.py PATH_TO_ATTRACTOR PATH_TO_TRANSFER PATH_TO_RECURRENCE_ZIP
```

## Rebuild the manuscripts

Use Tectonic from inside each manuscript directory, or run the comparison driver with Tectonic on the path and PyMuPDF 1.27.2.3 installed. The driver regenerates the [figure source](paper/figure.tex) using [the exact formula](scripts/figure.py), compiles both papers in temporary directories, tests references and embedded fonts, and compares page pixels at 1.3 times the PDF coordinate scale. It leaves the supplied PDFs intact.

```sh
python -B scripts/manuscripts.py
```

For manual typesetting in a working copy, run `tectonic paper.tex` in `paper` and `tectonic pulse.tex` in `pulse`. The recorded Tectonic run printed a system Fontconfig configuration notice. The TeX logs had no missing glyphs, unresolved references or overfull boxes. Both PDF font inventories and page comparisons passed. Changes of engine, fonts, TeX support bundle or renderer may affect pixel equality.

## What the checks establish

The [replay program](audit/Replay.lean) follows constants used in declaration types and bodies, adds mutually defined inductives and quotient primitives, rejects unsafe or partial declarations and rejects axioms outside the three listed above. It replays the closure in an empty Lean kernel environment and compares each resulting declaration. The independent checker consumes the Lean export and permits those same axioms. The [driver](scripts/verify.py) also checks project source hygiene and unchanged input hashes across the run.

The closure size includes dependencies from Lean and Mathlib. The path summaries follow project declarations only. File integrity, type checking and symbolic algebra are distinct checks. None establishes that an analytic argument is correct, that the formalization expresses every intended geometric claim, or that a result is original. See the [map](docs/PROOF_MAP.md) and [prior-art review](PRIOR_ART.md) before citing a result.
