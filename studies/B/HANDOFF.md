# Research handoff

The main result is [Theorem 1](paper/statement.tex) in the [manuscript](paper/paper.pdf). The question is whether one wave, with its incident data and nonzero group wave number fixed, grows through an unbounded sequence of actual curvature returns in the exceptional vacuum model.

## Status

| Target | Resolution | Principal files |
|---|---|---|
| Two passages | Exact composition through a regular intermediate measured cut | [Main](Proof/Repeated/Main.lean) |
| Any finite sequence | Ordered products and signed determinants in two measurement systems, with free transport through the gaps | [Partition](Proof/Repeated/Partition.lean), [Weight](Proof/Repeated/Weight.lean) |
| Infinitely many returns | Simultaneous growth of the two profiles and the augmented norm, with a real pointwise estimate for locations specified in advance | [Instability](Proof/Repeated/Instability.lean), [Event](Proof/Repeated/Event.lean) |
| One fixed component | A further common subsequence off one complex hyperplane | [Main](Proof/Repeated/Main.lean) |
| Spatial localization | Finite integrated speed is formal. The compact-data construction and its domain of dependence are analytic for a regular launch and a prescribed bounded interval. | [Horizon](Proof/Repeated/Horizon.lean), [localization](paper/localization.tex) |

## Reading and reproduction

1. Read the [statement](paper/statement.tex) and [boundary of verification](VERIFICATION.md#scope-and-limitations).
2. Inspect [the consumer theorem](audit/Contract.lean) and the [formal proof map](docs/PROOF_MAP.md). The word “physical” in the code is a predicate on the linear modal system.
3. Use a fresh extraction and the [recorded commands](VERIFICATION.md). The verification inputs include all earlier project sources needed for this proof. No sibling repository is required to build.
4. Review the [source comparison](PRIOR_ART.md), [research record](RESEARCH_LOG.md) and [review resolutions](docs/REVIEW.md) before generalizing any claim.

## Limits

The proof selects a background sequence of transverse returns and holds for almost every input after the observation positions have been prescribed. It allows neither a conclusion for every input nor a common null set for all real wave numbers and point sequences. The fixed component statement concerns a complex amplitude and a further subsequence. The wave number is fixed in group units.

A common nonlinear lifetime, the removal of the marking, absolute curvature growth in a uniformly sized Hubble region, and a theorem on strong cosmic censorship all remain unresolved by this work. No continuation of the research is needed to reproduce the stated linear theorem.
