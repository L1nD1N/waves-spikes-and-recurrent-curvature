# Waves, spikes and recurrent curvature

**L1nD1N and OpenAI Codex (AI co-author)**  
Four studies of vacuum spacetimes with two spatial symmetries · 1 January 2027

[Read the collected edition](book/collection.pdf) · [Introduction in LaTeX](book/overview.tex) · [Joint Lean statements](integration/Common.lean) · [Verification](VERIFICATION.md) · [Literature](PRIOR_ART.md) · [Contributors](CONTRIBUTORS.md)

What survives of the oscillatory approach to a spacelike singularity when the metric varies in space? In a vacuum model with two commuting spatial symmetries and nonzero twist, one can follow a constrained wave across many transitions, measure an evolving spatial contrast, and construct nearby nonlinear solutions with incompatible curvature tails.

The principal negative result concerns a specific notion of stability. **For almost every seed in D's four-dimensional ratio chart, and for each fixed deformation in Theorems 1 and 7, no neighborhood of those reference data guarantees that every allowed perturbation retains both signs of the Kretschmann scalar arbitrarily late throughout a prescribed bounded observation band.** For each band one compact interval of the spatial quotient suffices to support the changes. The first and second fundamental forms converge there with every fixed number of derivatives. Each approximating solution has its own eventual positivity time. The proof leaves the late dynamics of the surrounding collars open.

Start with [D, Theorems 1 and 7](studies/CD/paper/paper.pdf) for the nonlinear result, [the fixed support proof](studies/CD/paper/support.tex) for its localization and [the scope of verification](studies/CD/docs/PROOF_MAP.md) for what has been formalized. For the common argument, read pages 2–6 of the [volume](book/collection.pdf).

## A guide to the collection

The first six pages of the volume present a joint result with proof. The articles retain their original pagination and theorem numbers. The contents page and PDF bookmarks link to the articles and selected theorems.

| Study | Question | Volume pages | Sources |
|---|---|---:|---|
| A. One transition | How does an incoming wave cross one change of curvature regime? | 7–35 | [Paper](studies/A/paper/paper.pdf) · [Proof map](studies/A/docs/PROOF_MAP.md) |
| B. One wave | Can a single initial disturbance grow through an infinite sequence of returns? | 36–51 | [Paper](studies/B/paper/paper.pdf) · [Proof map](studies/B/docs/PROOF_MAP.md) |
| C. A spatial spike | Can spatial contrast contract to the curvature scale and disappear? | 52–92 | [Paper](studies/CD/pulse/pulse.pdf) · [Proof map](studies/CD/docs/PROOF_MAP.md) |
| D. Nonlinear recurrence | Can smooth changes of the data end the repeated changes of curvature sign? | 93–123 | [Paper](studies/CD/paper/paper.pdf) · [Proof map](studies/CD/docs/PROOF_MAP.md) |

## What the articles share

[`Common.common_returns`](integration/Common.lean) uses one homogeneous seed and one sequence of transverse return times. The late centers admit A's estimates at strength $3/2$. B's growth result applies to one constrained wave on that seed. D's negative curvature samples occur at those same seed times, with a different sequence for the positive samples. The linear wave and the exact nonlinear deformation are distinct objects.

A direct consequence makes the time dependence explicit. Let $M_{ij}$ be the Kretschmann scalar of the $i$-th settling approximant sampled at the $j$-th common return. The positions can move as long as they are eventually bounded below in the group chart. The two orders of limits give opposite infinities.

$$
\lim_{j\to\infty}\lim_{i\to\infty}M_{ij}=-\infty,
\qquad
\lim_{i\to\infty}\lim_{j\to\infty}M_{ij}=+\infty .
$$

[The Lean consumer](audit/Contract.lean) specializes the statement to a fixed nonzero twist and a fixed deformation. The additive clock constant varies continuously with the seed in this normalization. No uniformity in $i$ or diagonal limit is asserted.

The connection with C is through the exact equations. [`Common.exact_layer`](integration/Common.lean) recovers the four local layer equations, including spatial terms, at each point of D's exact strip. The hypotheses for C's open data sets and long finite windows require their own estimates. There is no inference of infinitely many spikes in a single development.

## Reproduction and limitations

Run `python -B scripts/check.py` in an unchanged extraction. The [full instructions](VERIFICATION.md) reconstruct the joint Lean project, check all named roots and regenerate the volume. Three frozen source packages preserve the four original articles. The joint build accepts overlapping files only when their bytes agree.

The Lean proofs cover the stated reduced systems and the precise results in the proof maps. Metric reconstruction, substantial nonlinear estimates, the compact support argument and the past-cone family retain written proofs. No distribution on arbitrary inhomogeneous perturbations is assumed. The collection gives no general theorem about extendibility, visibility at infinity or cosmic censorship.

Original code uses [MIT](LICENSE). Original text, figures and LaTeX use [CC BY 4.0](LICENSE-TEXT.md). See the [source notices](CONTRIBUTORS.md), [citation](CITATION.cff) and [handoff](HANDOFF.md). The manuscripts have undergone internal checks. They have not been externally peer reviewed.
