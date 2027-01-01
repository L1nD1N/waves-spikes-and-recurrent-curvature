# Spatial waves through a curvature transition in exceptional vacuum Bianchi VI(−1/9)

**L1nD1N and OpenAI Codex (AI co-author)** · [Contributions and provenance](CONTRIBUTORS.md)

[Read the paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Proof map](docs/PROOF_MAP.md) · [Verification](VERIFICATION.md) · [Prior work](PRIOR_ART.md)

What does one change of Kasner regime do to a gravitational wave? We study local linear perturbations of vacuum solutions with two commuting spatial symmetries. The actual homogeneous background has nonzero Killing twist. The perturbation varies in the remaining spatial direction. We compare increasingly isolated passages, with a prescribed geometric clock and a separate choice of incident data on each window.

## Main results

**Transmission.** Once the constraints and spatial coordinate freedom have been removed, there are four independent complex amplitudes at each nonzero frequency. We keep two further constrained amplitudes in the norm. This gives both a uniform energy estimate and regular coordinates at the observation cuts. After matching the light propagation and factoring out the incoming and outgoing Kasner evolutions, the four free coefficients obey an explicit symplectic shear law. The error estimate is uniform over all positive frequencies relative to the largest gain. A second formula resolves the individual channels when the incoming wavelength grows with the observation window.

**A limit that fails.** Dropping the frequency weight can leave an error asymptotic to one on a single unit input. There is also a distinct obstruction in the four-derivative norm at frequencies comparable to the central normalized twist strength. These two obstructions use different coordinates.

**Physical signals.** The following experiments use strength $m=3/2$. Here $\kappa$ is the positive wave number in a group coordinate centered at the return, and $L$ is the half-length of the matched interval.

| Incident scale and observation | Conclusion |
|---|---|
| $\kappa=e^{-L}$, observation at the center | A signed spatial derivative grows as $(111/50)\kappa^{-1/2}$ from bounded data. The incoming Kasner continuation with identical cut data gives at most $5\sqrt{53}\,\kappa^{5/2}$. |
| $\kappa=e^{-L}/2$, comparisons at $-L$ and $L$ | For one input, two signed contrasts from Weyl curvature have limiting ratios about $-0.718585$ and $-8.512828$. Their magnitudes decrease and increase respectively. |
| Same second input, earlier output at $\log(1/\kappa)/10$ | A local projected gradient grows as $(2960/2197)\kappa^{-1/4}$ in magnitude, from a finite nonzero entrance limit. The earlier cut is essential. |

The paper gives a local nonlinear realization for each window. Its allowable amplitude may shrink. Neither the repeated propagation of a single incident wave nor the stability of a general singularity is settled. No conclusion about strong cosmic censorship follows.

## What has been checked

The [Lean statement contract](audit/Contract.lean) checks the fixed-strength, normalized formulation, including existence, simultaneous frequency control, the unreduced lift and the linear measurements on interior backgrounds. The paper also gives quantitative rates uniform on compact strength intervals. The spacetime reduction, the nonlinear local families and those explicit coefficient rates are established analytically. See [the scope table](docs/PROOF_MAP.md) for all boundaries.

Selection on almost every homogeneous background uses an [earlier individual limit-set theorem](https://github.com/L1nD1N/bianchi-vi-essential-attractor/blob/e18d56274ec981f2adede12c464d4758ab053489/Proof/Bianchi51/Main.lean#L79-L95). The current Lean project is standalone and states the hypotheses of its prescribed-return results explicitly. This is a research manuscript with computational and formal checks. It has not undergone external peer review.

## Reproduce

From a fresh copy, run the integrity check first. With Python 3.10+, Git and Elan available, the core commands are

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

See [verification instructions](VERIFICATION.md) for the kernel tools, numerical checks, figure and paper. See [handoff](HANDOFF.md) for the shortest reading route and [research log](RESEARCH_LOG.md) for failed approaches.

## Terms

Original code is available under [MIT](LICENSE). The manuscript, figure and original explanatory text are available under [CC BY 4.0](LICENSE-TEXT.md). Third-party works and dependencies retain their own terms. See [CITATION.cff](CITATION.cff) for attribution.
