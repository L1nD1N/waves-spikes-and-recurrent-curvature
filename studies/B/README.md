# Growth of a single constrained wave through recurrent curvature transitions

**L1nD1N and [OpenAI Codex](https://github.com/codex) (AI co-author)** · [Contributions and provenance](CONTRIBUTORS.md)

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean theorem](Proof/Repeated/Event.lean) · [Proof map](docs/PROOF_MAP.md) · [Verification](VERIFICATION.md) · [Prior work](PRIOR_ART.md)

A wave can grow through one change of Kasner regime and decay through the next. Can one initial disturbance still grow through infinitely many changes of regime on the same spacetime?

For linearized vacuum waves preserving a marked commuting pair of spacelike symmetries on an exceptional Bianchi VI(−1/9) background, the answer is **yes along a sequence of transverse returns**. The incident wave is chosen once. Its spatial wave number is fixed in a logarithmic group coordinate, including across the intervals between transitions.

## Main result

For Lebesgue almost every background in the ratio chart, select returns at Hubble times $T_j$ approaching one signed curvature center. The sequence depends only on the background. Fix any nonzero group wave number, any finite initial time and one observation point on each returning slice. For almost every incident vector in $\mathbb C^4$, a single constrained solution has all of the following properties.

| Quantity | Conclusion along the selected returns |
|---|---|
| Norm of four real variations at the prescribed points | Tends to infinity and is eventually at least $C\sqrt{T_j}/j^p$ for each $p>1/4$ |
| Both complex observation norms and the augmented quotient norm | Same conclusion for each $p>1/8$ |
| One fixed component of the complex area-and-shape measurement | At least $C(v)\sqrt{T_j}$ on a further common subsequence for every input outside one complex hyperplane |

The real values compare nearby geometries at matching orbit area and off-diagonal shape coordinate. They use a fixed Killing pair. The exceptional set of incident vectors can depend on the sampling points. The proof does not choose the sampling phase after seeing the input.

## Why the accumulation can be computed

For either observation system, the signed complex determinant of transport **between regular measured cuts** in group phase is

$$
\det_{\mathbb C}\mathcal T(t,s)
=\exp\left(4\int_s^t(n^2+a^2)\,d\tau\right)\frac{B(t)}{B(s)}.
$$

Here $n=N_-$ and $a=A$ in Hubble variables. The two endpoint factors are given in the [measurement calculation](paper/measurements.tex). They have nonzero limits at the selected center. The free variables carry the solution through intermediate zeros of the observation coordinates. The individual gains can depend strongly on frequency. A real four-dimensional minor of the measured map controls cancellation at a prescribed event.

[Earlier work](https://github.com/L1nD1N/exceptional-vi-wave-transfer/tree/df698c0712cad6b4a2e530e73ed7015ba63cb735) treats one transition at a time. This result uses a single initial value problem and the exact intervening evolution.

## Verification boundary

The Lean sources cover the normalized background, the constrained modal evolution, the two observation maps, the exact finite products, the return selection, finite propagation radius, and the growth assertions. The [formal statement](Proof/Repeated/Event.lean) is `Repeated.pointwise_instability`. The [fixed-channel result](Proof/Repeated/Main.lean) is `Repeated.Returns.one_channel`.

The metric interpretation, normalized first-derivative comparison and compact localization are analytic arguments in the paper. A launch with $W\ne0$ permits one compact initial disturbance on the quotient line to reproduce the wave on any **prescribed bounded group interval** for all finite past times. The result gives no uniform nonlinear lifetime, no unmarked curvature blow-up theorem and no conclusion about general strong cosmic censorship.

For a fresh build with Git, Elan, Lean 4.36.0 and Python 3.10 or later, run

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
```

See [verification instructions](VERIFICATION.md) for the independent checker, the finite-cut experiment and the exact scope of the recorded runs.

## Attribution and licensing

Original code is available under [MIT](LICENSE). The manuscript, figure and explanatory text are available under [CC BY 4.0](LICENSE-TEXT.md). [Upstream notices](CONTRIBUTORS.md) and [citation metadata](CITATION.cff) accompany this research manuscript. Computational and AI-assisted review is not external peer review.
