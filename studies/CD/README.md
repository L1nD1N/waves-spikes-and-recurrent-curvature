# Vacuum spikes and recurrent curvature transitions

**L1nD1N and OpenAI Codex (AI co-author)**  
Research manuscripts and Lean 4 sources · 1 January 2027  
[Contributions and provenance](CONTRIBUTORS.md) · [Literature comparison](PRIOR_ART.md) · [Proof map](docs/PROOF_MAP.md) · [Verification](VERIFICATION.md)

Two questions motivate these papers. Can a spatial curvature spike form and disappear under small changes of the incoming data? If one solution exhibits arbitrarily late curvature transitions, must every sufficiently close solution do so in the same region?

## Formation and resolution of vacuum spikes without a reflection condition

[Manuscript](pulse/pulse.pdf) · [LaTeX](pulse/pulse.tex) · [Width estimates](pulse/narrow.tex) · [Two pulses and resolution](pulse/resolve.tex)

We work with two commuting spacelike Killing fields and nonzero twist. In one regime we follow a moving zero through a large twist pulse and obtain two slopes for the distance between invariant readings on a common curvature level. In a second regime a spike that initially spans many curvature radii contracts to a curvature scale and subsequently disappears on a fixed arc. A single freely falling observer also detects the change. The incoming ball is open in the stated normalized constraint data. The estimates cover increasingly long, finite intervals as the data scale varies.

## Dense Kasner capture and the loss of recurrent curvature transitions

[Manuscript](paper/paper.pdf) · [LaTeX](paper/paper.tex) · [Dense capture](paper/capture.tex) · [Compactly supported changes](paper/support.tex) · [An infinite family on a cone](paper/trace.tex)

In the expanding vacuum Bianchi VI$_{-1/9}$ model the initial states converging to one specified Kasner point form a dense set of Lebesgue measure zero in the positive four-dimensional chart. The target is the same in every open set. A trapping argument at a resonant direction supplies the exceptional solutions.

For almost every seed in that chart an exact nonlinear deformation has a Kretschmann scalar unbounded in both signs along two sequences. Smoothly approximating data can instead give eventual divergence to positive infinity. Nonzero deformations have points with two independent scalar curvature gradients. Given a bounded interval of normal labels, the changes can be confined to a single compact interval of the spatial quotient while retaining the settling development on the prescribed band. The time after which the scalar stays positive may vary with the perturbation.

The appendix constructs an infinite family with independent weighted trace choices and one central timelike geodesic. This result is local to a narrowing cone. It leaves open the behavior of typical perturbations in an infinite-dimensional space.

## Reading the evidence

- The [main Lean statements](audit/Contract.lean) expose the quantifiers. [Dense capture](Proof/Nonlinear/Density.lean) and [the reduced curvature alternative](Proof/Nonlinear/Physical.lean) are proved from the displayed definitions. The [normalized result](Proof/Nonlinear/Main.lean) includes a moving spatial profile.
- For the spike paper the machine-checked parts are specific ordinary differential and differential-algebraic estimates. Full metric reconstruction, the analytic partial differential equation bounds, compact support selection, the trace construction and geodesic arguments are paper proofs. The [claim-by-claim map](docs/PROOF_MAP.md) distinguishes them.
- [Verification instructions](VERIFICATION.md) describe two project builds, the [axiom report](evidence/axioms.log), [kernel replay](evidence/replay.log), independent [nanoda check](evidence/nanoda.log) and [exact symbolic cross-checks](evidence/profile.json). Run `python -B scripts/check_bundle.py` in an unmodified extraction for a quick integrity check.
- [The six collapse preprints](docs/VACUUM_COLLAPSE_REVIEW.md) concern related stability questions. None enters the formal or analytic proofs. Neither manuscript draws a conclusion about event horizons, visibility at infinity or cosmic censorship.

See the [research record](RESEARCH_LOG.md) and [handoff](HANDOFF.md) for proof boundaries and reproducibility. These are research drafts. The internal reviews and formal checks do not constitute peer review.

## Use and attribution

Original Lean and Python code is available under the [MIT license](LICENSE). Original manuscripts, LaTeX, figure and explanatory text are available under [CC BY 4.0](LICENSE-TEXT.md). Incorporated works and external dependencies retain their respective notices. Please keep the [contribution record](CONTRIBUTORS.md) with the sources and cite the appropriate manuscript by title. The [citation file](CITATION.cff) describes the combined collection.
