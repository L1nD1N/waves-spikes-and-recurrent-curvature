# Reading and checking the collection

**Edition of 1 January 2027.** Four manuscripts and a shared introduction. The papers retain separate titles, statements, pagination and proof records. A and B have separate source trees. C and D share the `studies/CD` verification project and have separate LaTeX source directories.

## Where to start

For the stability question, read [D, Theorems 1 and 7](studies/CD/paper/paper.pdf) alongside the [fixed support argument](studies/CD/paper/support.tex). For a short overview of the relation to the other three studies, see pages 2–6 of the [collected edition](book/collection.pdf). The original articles can be read independently. An extracted copy of each component retains its own [A](studies/A/HANDOFF.md), [B](studies/B/HANDOFF.md) or [C and D](studies/CD/HANDOFF.md) handoff and its own file manifest.

## Joint argument

1. Select the positive-chart reference and the two return sequences of D. Only the sequence of negative samples is used to align A and B. Orient the two signed seed components once. The limit center satisfies A's budget condition at strength $3/2$. For any prescribed tolerance, first fix a sufficiently large window length, then take the return index sufficiently large.
2. In B, first choose the nonzero frequency, launch time and observation points. Intersect the two full-measure amplitude sets. One solution realizes both the augmented estimate and the real measurement. The latter uses the tilted spatial coordinate given in the introduction.
3. For the unscaled curvature in D, first hold one return fixed and use finite-time continuity. In the reverse order each captured approximant eventually has positive scalar tending to infinity. Individual thresholds need not agree. The proof in [Common.lean](integration/Common.lean) treats continuous variation in the additive clock constant. At a fixed twist this variation is essential. The [consumer](audit/Contract.lean) makes that specialization explicit.
4. A separate derivation supplies the four local equations used in C for the solutions in D. The two regimes of C require additional interval estimates. The diagram of logical implications branches at this point.

## Limits of interpretation

- Linear growth alone gives no error bound for the nonlinear problem over infinitely many passages. The growing perturbation has not been identified with the tangent of D's exact deformation.
- The compactly supported perturbations in D exclude universal persistence for the stated reference data on any prescribed bounded band. The support is compact in the spatial quotient. The proof does not cover the whole exterior of the band. The infinite family on a cone has its own data prescription and observer.
- Almost-everywhere claims use the finite-dimensional measures in the articles. A distribution on unrestricted vacuum initial data has not been introduced. Generic nonlinear stability, global extendibility and visibility from infinity remain outside these conclusions.
- [Prior work](PRIOR_ART.md) includes an unresolved literature comparison and a dedicated [review of the six collapse preprints](studies/CD/docs/VACUUM_COLLAPSE_REVIEW.md). No theorem from that series serves as a premise here.

## Provenance and reproduction

[Verification](VERIFICATION.md) lists the commands, formal scope, dependency graph and checker results. An unchanged copy should pass `python -B scripts/check.py` before any build. The generated top-level Lean tree is reproducible from the embedded source trees. The archive need not contain compiled modules, dependency checkouts or an exported proof stream. The [contribution record](CONTRIBUTORS.md) lists the licenses and source editions. The [joint citation](CITATION.cff) and individual paper titles distinguish the edition from its component studies.

The original records of mathematical development are available for [A](studies/A/RESEARCH_LOG.md), [B](studies/B/RESEARCH_LOG.md) and [C and D](studies/CD/RESEARCH_LOG.md). Internal reviews and checker runs are documented separately from claims of novelty. The joint introduction contributes the compatible return witnesses and limit argument. It does not claim a new general theory of oscillatory singularities.
