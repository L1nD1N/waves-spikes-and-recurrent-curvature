# Research handoff

The two [manuscripts](README.md) concern nonlinear vacuum evolution with a marked commuting pair of spacelike Killing fields and nonzero twist. They can be read independently. The [claim map](docs/PROOF_MAP.md) lists the exact boundaries of formalization. Both manuscripts have complete written arguments within their stated scopes. Internal mathematical checks have been performed. External assessment is outstanding.

## Where to start

1. Read Theorems 1, 3 and 7 of [Dense Kasner capture](paper/paper.pdf) together. Distinguish the four-dimensional density theorem, exact deformations on the entire strip, and compactly supported changes of the data on a quotient line. Look at [the printed formal interfaces](evidence/contract.log) before interpreting the word “physical” as an identification with a four-dimensional curvature tensor.
2. Read Theorems 2 and 3 of [Formation and resolution](pulse/pulse.pdf) as separate parameter regimes. In the first, the distance under study shrinks in absolute units but still spans many local curvature radii. In the second, a scalar contrast reaches a curvature scale and disappears on a common arc. The endpoints of the experiment depend on a scale in the incoming data.
3. [The past cone](paper/trace.tex) concerns one solution for each infinite coefficient sequence. The central curve is a geodesic. The moving profile in [the other construction](paper/profile.tex) has its own centers tending to spatial infinity.
4. See [the prior-art comparison](PRIOR_ART.md), [the collapse review](docs/VACUUM_COLLAPSE_REVIEW.md) and [the research record](RESEARCH_LOG.md) for the relevant comparisons, unresolved manuscript and failed shortcuts.

## Verification

Run `python -B scripts/check_bundle.py` in an unchanged extraction. For a fresh project build, [the verification record](VERIFICATION.md) gives the commands, tool versions, optional cross-checks and evidence paths. Keep one unmodified extraction for reference. The package does not need a local checkout of any earlier manuscript.

## Boundaries for interpretation

- Every open set of positive ratio seeds contains a point attracted to the specified Kasner state. Almost every such seed instead has recurrent curvature transitions. This is compatible with density of a null set.
- For the reference family of Theorem 1 the two signs are unbounded on separate time sequences. The smooth approximants lose the negative sign on the specified band. The surrounding collars have no asserted late-time behavior.
- Uniform persistence under every sufficiently small perturbation on that band is excluded at these reference data. No probability distribution has been supplied for general inhomogeneous perturbations. Stability on other subsets, with different quantifiers or in geometries without these symmetries remains undecided by this work.
- The analytic estimates on growing intervals, metric reconstruction, fixed-support selection and trace construction have no end-to-end Lean certification. The symbolic checks do not replace these estimates. Any use of broader stability or censorship conclusions would require a separate argument.
- If the cited unpublished manuscript on spatial homogeneity becomes accessible, the first comparison to revisit is the curvature rank argument on infinitely many returns. No priority claim is made here.
