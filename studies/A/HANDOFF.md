# Handoff

## Status

The selected problem is the response of constrained, spatially nonconstant, local vacuum modes crossing one increasingly isolated curvature transition on an interior exceptional Bianchi VI(−1/9) solution. The study ends with the one-passage estimates and explicit signals. The manuscript is a research candidate. No external acceptance or priority determination is claimed.

## Short reading route

1. Read Theorems 1–3 and Corollary 4 in [the paper](paper/paper.pdf) for the claim, input scales, two experiments and external selection hypothesis.
2. Read [the local equations](paper/background.tex) and [the quotient](paper/quotient.tex). The fixed group wave number and the fixed incoming argument are distinguished in [Proposition 9](paper/fixed.tex).
3. Review the [energy estimate](paper/uniform.tex), [exact frame](paper/factor.tex) and [endpoint bounds](paper/endpoints.tex). The all-frequency comparison is relative to the largest gain. The rescaled law retains all four columns.
4. Compare [the center](paper/crest.tex), [the Weyl definition](paper/weyl.tex), [tail separation](paper/tails.tex), [actual measurements](paper/actual.tex) and [local metric estimates](paper/local.tex).
5. Check [the precise formal scope](paper/discussion.tex), [proof map](docs/PROOF_MAP.md), [consumer signatures](audit/Contract.lean) and [reproduction guide](VERIFICATION.md). The last contract example keeps both contrasts and the earlier gradient on the same quantified solution.
6. For priority and known pitfalls, read [PRIOR_ART.md](PRIOR_ART.md) and [RESEARCH_LOG.md](RESEARCH_LOG.md).

## Conventions worth preserving

- Time increases toward the past singularity. Central time is zero. The orientation and the sign of the curvature variable are aligned on each visit. The signed twist in the curvature calculation is the negative square root of the normalized strength.
- The positive spatial frequency is defined relative to the centered group coordinate. The real solution is the real part of a complex amplitude times the spatial phase. All terms must use the same phase. Negative frequencies follow by conjugation. The exact zero mode is excluded.
- $p$ and $b$ are constrained amplitudes. Fixing the speed variation to zero is a legitimate representative at a cut. Its time derivative must be evaluated using the full lift. `Passage.Window.common_lift` reconstructs a genuine solution on the whole interval.
- The two incident arguments are 1 for the central signal and 1/2 for the Weyl tests. The latter use $V=-Y_m/C_m$. The signed symmetric-cut contrast ratios are distinct from the peak norm of a local gradient. A phase shift or an overall change of incident normalization can obscure these distinctions.
- The normalized theorem holds at each fixed $m>0$ with an existential central radius chosen after the length. The explicit estimates uniform over compact strength ranges are analytic. The individual-orbit input to Corollary 4 is pinned separately. A verified normalized experiment can be constructed without that input.

## What remains outside the result

No single incoming perturbation is tracked across the full sequence of returns. No common nonlinear amplitude radius, generic nonlinear instability, global compactification or conclusion about the regularity of an extension through the singularity is obtained. The analysis retains two commuting spatial symmetries.

The geometric derivation and further analytic statements listed at the end of the proof map have not all been encoded in Lean. A future review should check the geometric comparison at fixed curvature, the rate bounds across the change of endpoint regime and the relation of the selected visits to the earlier background result before using stronger interpretations. Every quantitative claim should keep its incident scale and observation rule.
