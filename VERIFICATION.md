# Verification of the collected edition

The three original packages remain independently readable and verifiable. See [A](studies/A/VERIFICATION.md), [B](studies/B/VERIFICATION.md) and [C and D](studies/CD/VERIFICATION.md). This record concerns the combined project, the [new Lean statements](integration/Common.lean) and the [collected volume](book/collection.pdf).

## Scope of verification

| Claim | What was checked | Boundary |
|---|---|---|
| A, B and D share return times | `Common.common_returns` reuses one witness from `Nonlinear.physical_alternative`. It proves late applicability of the passage estimates, growth for one linear solution and the two curvature limits. | A uses a normalized clock on each window. B is linear on the seed. The time labels inherited by D do not have to be equal proper times. |
| Opposite iterated limits | `Common.interchange_fails` gives three ordinary limits, including convergence at each fixed return. `Common.fixedScale_limit` and the [consumer](audit/Contract.lean) account for the changing clock at fixed nonzero twist. | The infinity notation in the overview summarizes those three limits. No simultaneous or diagonal limit is inferred. |
| The local equations of C hold in D | `Common.exact_layer` gives `Nonlinear.Layer.Jet` everywhere in the exact strip. Its proof retains both spatial derivative terms. | It does not imply the data hypotheses in the two finite experiments of C. |
| Geometric interpretation and localization | The original proofs give the metric reconstruction, curvature identification, estimates on long finite windows, fixed support and the cone argument. | These steps have written proofs. They have no blanket Lean certificate. See the [claim-by-claim comparison](studies/CD/docs/PROOF_MAP.md). |

## Recorded run

- The [archive inventories](evidence/editions.json) record 237, 373 and 540 files respectively, including each component manifest. The [assembler](scripts/assemble.py) compares overlapping sources byte by byte. The 165, 303 and 459 Lean modules give [526 distinct files](evidence/union.json) before the additional joint module. The package manifests agree after normalizing the project name.
- Lean 4.36.0 on Windows x86-64, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All [nine checkouts](evidence/pins.json) matched the [manifest](studies/CD/Proof/lake-manifest.json), including Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The project build directory was initially absent. The host reused its installed compiler, dependency checkouts and external package caches. [Component build](evidence/union-build.json) and [joint target](evidence/common-build.json) both succeeded. The [import graph](evidence/modules.dot) reaches all 527 modules in 775 directed edges.
- The [inventory](evidence/entry-points.tsv) matches the declaring modules of 1,190 roots from A, 145 from B, 407 from C and D, and 11 from the joint file. The 1,753 entries include auxiliary lemmas. They do not measure the number of mathematical results. The [verification record](evidence/verification.json) includes digests of 535 inputs, including the Lake configuration and audit files.
- All [axiom queries](audit/Axioms.lean) have [answers](evidence/axioms.log). Of these, 1,746 use `propext`, `Classical.choice` and `Quot.sound`. Seven use only `propext` and `Quot.sound`. The [replay program](audit/Replay.lean) rejects unexpected axioms, unsafe declarations and partial definitions in the closure. An initially empty Lean kernel [accepted and matched 62,079 declarations](evidence/replay.log).
- The separate checker **nanoda** accepted the full export. The driver selected 189 covering roots plus required primitive names, then checked for all 1,753 individual theorem records with proof fields in the exported data. The export had 629,755,949 bytes and SHA-256 `d6ee61684e787cfa9dc20eed219005b75120c8c856ef1d50c4675e121524a7eb`. The checker produced an [empty log](evidence/nanoda.log) and returned status zero as recorded in [verification.json](evidence/verification.json). The export is regenerated in temporary storage. The component package describes separate [checker controls](studies/CD/evidence/controls.json).
- The [reference table](evidence/direct-uses.tsv) contains 610,173 outgoing references from the audited project namespaces. Its edges represent dependencies of declarations, including their types. The [path index](evidence/paths.json) and [1,041 selected paths](evidence/paths.tsv) make specific uses inspectable. They do not establish that each dependency is indispensable.
- The [volume record](evidence/book.json) covers all 123 pages, 93 bookmarks and 959 links, including 66 external links. Each page was compared with the relevant input at 1.3 times PDF coordinate scale. Link checks concern positions and destinations in the file. They do not guarantee continued availability of external websites.

## Reproduction

Use an unmodified extraction with short paths. The integrity check needs Python 3.10 or later. A full rebuild also uses Git, Elan and the pinned Lean installation with `leanexport` and `nanoda_bin` in its binary directory. The exporter uses format 3.1.0. A new machine needs access to the pinned dependencies and the Mathlib cache. None of the other local research directories is required.

```sh
python -B scripts/check.py
python -B scripts/assemble.py
cd Proof
lake exe cache get
cd ..
python -B scripts/build.py
python -B scripts/common.py
python -B scripts/modules.py
python -B scripts/verify.py --external
python -B scripts/paths.py
python -B scripts/check.py --after-build
```

The first command checks the supplied files and evidence, including the three embedded manifests. It does not compile Lean. The second command constructs `Proof` and refuses to replace a different source. The build defaults to four threads for the components and two for the joint target. The last check allows new top-level evidence, including changed timestamps, and checks materialized inputs. Run component rebuilds in separate copies to preserve their original checksums. No platform-independent binary identity is assumed.

To rebuild the introduction and rebind the articles in temporary storage, install Tectonic 0.17.0 and PyMuPDF 1.27.2.3. The first run may fetch the TeX resources. The following comparison leaves the supplied volume intact.

```sh
python -B scripts/book.py
```

The [cover source](book/profiles.tex) is regenerated from the [two exact rational profiles](scripts/cover.py) in D, Theorem 8. For the individual articles use the instructions in the three records linked above. Rendering, algebra checks and proof checking serve different purposes. None constitutes scientific peer review.
