# Verification record

The primary result is [`Repeated.pointwise_instability`](Proof/Repeated/Event.lean). The Lean model starts with the normalized homogeneous flow and the constrained tilt equations. See the [proof map](docs/PROOF_MAP.md) and [boundary of verification](#scope-and-limitations).

## Recorded run

| Check | Result | Inspect |
|---|---|---|
| Toolchain | Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Windows x86-64 | [Version](evidence/version.log), [binary fingerprints](evidence/tools.json), [pin](Proof/lean-toolchain) |
| Project build | Empty project build directory at launch, four Lean threads, target `Repeated`. All 303 project modules built. | [Run](evidence/build.json), [output](evidence/build.log) |
| Sources | 44 modules in `Proof/Repeated` plus its umbrella, 246 homogeneous and 12 tilted-equation source modules. All 258 reused files match the pinned Git blobs. | [Inventory](evidence/upstream.json), [comparison](evidence/upstream-comparison.json) |
| Dependencies | Nine package revisions matched, no tracked differences or nonignored untracked Lean files in those checkouts. Mathlib is pinned to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. | [Manifest](Proof/lake-manifest.json), [records](evidence/pins.json) |
| Independent use of the theorem | Two Lean consumer examples extract simultaneous divergence on an actual crossing sequence and frequency equality of the pair determinant. | [Source](audit/Contract.lean), [elaboration](evidence/contract.log) |
| Public names | 145 explicit public theorems and lemmas in the new modules reconciled against compiled declaration names and module ownership. | [Driver](scripts/roots.py), [inventory](audit/Inventory.lean), [roots](audit/roots.txt), [module assignments](evidence/entry-points.tsv) |
| Axioms | All 145 queries returned exactly `propext`, `Classical.choice` and `Quot.sound`. | [Queries](audit/Axioms.lean), [individual results](evidence/axioms.log) |
| Empty-environment replay | Lean's kernel accepted and matched 54,167 declarations in the transitive closure. | [Driver](audit/Replay.lean), [output](evidence/replay.log) |
| Independent checker | Exported 439,189,851 bytes from 13 covering roots. The parser found all 145 requested theorem records with proof fields. Nanoda exited with status 0. | [Run metadata and hashes](evidence/verification.json), [silent checker output](evidence/nanoda.log) |
| Graph | 303 modules, 431 project import edges, 165,302 direct constant references from project declarations, 561 selected paths from nine entry points. | [Graph](evidence/modules.dot), [direct uses](evidence/direct-uses.tsv), [paths](evidence/proof-paths.tsv), [counts](evidence/reachability.json) |
| Numerical check | The largest recorded discrepancy was below $4\times10^{-11}$. | [Code](checks/transport.py), [results](evidence/transport.json), [environment](evidence/checks.json) |
| Repeat run | Separate extraction, empty project build directory, repeated kernel checks, inventory, dependency graph and numerical integration. | [Comparison](evidence/reproduction.json) |

The proof export SHA-256 on this host was `2592a0e6e6fb67d7843f3a9c46625d95dc87a766c0d159974ec2d4a2162d969a`. The temporary NDJSON export is regenerated during checking. The external checker is normally silent on success. Its exit status is captured in the JSON record.

## Reproduce from a fresh extraction

Use Git, Python 3.10 or later, Elan and the pinned Lean installation. The formal drivers use the Python standard library. The recorded installation includes `leanexport` and `nanoda_bin` in the same directory as the executable selected by `elan which lean` inside `Proof`. The parser expects Lean export format 3.1.0. Fetching the pinned dependency checkouts and their caches requires network access on a fresh machine.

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

Run the integrity check before modifying the supplied evidence. The checksum list covers the distributed files except itself. The after-build option allows generated logs to change while checking the frozen formal inputs and recorded result counts. The build driver defaults to four threads. The proof audit records source hashes before and after the run. Without the external checker, omit `--external` to run the consumer examples, axiom checks and Lean kernel replay. The full after-build check requires the external run.

For a separate comparison against historical Git objects, supply local clones containing the two revisions in [the source record](CONTRIBUTORS.md).

```sh
python -B scripts/compare_upstream.py PATH_TO_ESSENTIAL_ATTRACTOR PATH_TO_WAVE_TRANSFER
```

## Reproduce the finite-cut example and the paper

The numerical integration is separate from Lean. In a Python environment with the pinned packages, use

```sh
python -m pip install -r checks/requirements.txt
python -B scripts/checks.py
python -B checks/figure.py
tectonic paper/paper.tex
```

The checked-in vector figure permits compilation without the numerical packages. The recorded TeX build used Tectonic 0.17.0. The figure plots the background and the singular values of the area-and-shape transfer from the first to the third cut. For each frequency and each of the two destination cuts the five errors in [the data](evidence/transport.json) are, in order, the projected evolution error, the level reading error, its determinant ratio error, the pair reading error and its determinant ratio error. Small numerical discrepancies are a check on the implementation. No numerical output enters the theorem.

For a same-host repeat, perform the formal and numerical runs in two separate extractions and run `python -B scripts/compare.py PATH_TO_SECOND_COPY` in the first. The comparison checks the source hashes, theorem lists, export record, experiment and selected logs. Build times may differ. The two recorded runs used the same compiler, the same pinned package checkouts and their existing compiled caches. No project build products were shared. Neither the compiler nor all external packages were rebuilt from source. Binary identity on other platforms is not presumed.

## Scope and limitations

- The root set is the explicit public theorem list in the new `Repeated` modules. Private helper declarations and upstream dependencies used by these roots are covered by transitive replay. The closure count includes library declarations. It is not a count of new results.
- The axiom scan, empty-kernel replay and independent checker allow only the three standard Lean axioms named above. The source scan rejects proof placeholders and selected unsafe shortcuts. The independent checker uses the same exported declarations, and does not check the English interpretation.
- The project graph records outgoing references from project declarations. Library declarations are part of the full kernel closure even though the path summaries follow project nodes only. The main entry reaches both `Bianchi51.typical_attractor` and `Bianchi32.Occ.pick_time`. The fixed component and finite partition results are independently audited roots.
- The analytic metric interpretation of the areal formulation, matching with a marked Killing pair, normalized first-derivative comparison, characteristic propagation, compact initial data and finite-domain nonlinear realization are written out in the [paper](paper/paper.pdf). We make no claim of a formalized nonlinear Einstein development.
- The project establishes linear growth in specified measurements along selected returns. It gives no theorem about the sign of a general Lyapunov exponent, unmarked curvature growth, uniform nonlinear evolution or strong cosmic censorship.
