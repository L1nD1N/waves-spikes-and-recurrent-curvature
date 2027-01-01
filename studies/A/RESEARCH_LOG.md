# Research record

31 December 2026. This record follows the mathematical decisions in the order relevant to the proof. Drafts and exploratory computations have no status as theorems.

## 1. Scope fixed before the calculation

We selected one isolated curvature passage on an interior exceptional vacuum background. The incident wave must have genuine spatial dependence, satisfy the constraints and be compared at geometrically specified cuts. The interval grows as the central error decreases. A calculation confined to the type II boundary, a change of homogeneous parameters or continuous dependence on a fixed time interval would leave the question open.

The literature search found close precedents for the reference profile, the areal system, Bessel channels, propagation of specific differences and curvature rank. The [comparison](PRIOR_ART.md) identifies the passages and the narrower claim pursued here.

## 2. Clock and constraints

**Failed approach.** Comparing waves at identical coordinate times and ignoring the spatial translation leaves a principal coefficient error multiplied by the frequency. An arbitrarily small speed error can then have order-one phase effect. A near match of the two backgrounds by itself gives no uniform estimate at large frequency.

**Resolution.** Center the group coordinate at the return, integrate the conformal radius and translate the spatial phase. In matched time the principal block is identical and skew-Hermitian. The argument keeps the twist of the actual background throughout.

**Second difficulty.** At each cut the scalar constraint permits elimination of $b$. The resulting four-derivative system has a term of size $N/\kappa$. At $\kappa$ proportional to the central normalized twist strength $N_0$, the limiting generators differ even on a fixed neighborhood of the center. This led to the sharp cutoff in Proposition 7.

**Resolution.** Retain $b$ and the shape primitive $p$ alongside the four derivatives. The constraint identities remove the problematic phase terms. The four physical degrees of freedom are recovered by two regular cut pivots. A near projection suffices for comparing differences. To preserve the short-time norm prefactor, use the polar isometry between the two kernels.

## 3. Factoring out the Kasner intervals

The exact reference calculation reduces to two scalar oscillator pairs. We checked both directions of the transformation and retained the coupling obtained by direct variation of the nonlinear wave equations. The fixed-frequency comparison is a symplectic shear.

**Rejected extrapolation.** Its largest coefficient grows like $\kappa^{-2m}$. A canonical rescaling absorbs that power. Neither the size of one free coefficient nor a fixed-frequency limit decides the fate of a bounded physical input. In the simultaneous limit with incoming argument $x=\kappa e^L$ small, the third unit column has absolute error tending to one in the original comparison.

**Resolution.** Use two statements. The weighted estimate compares the complete transfer to the shear relative to its largest gain. A common shift of the order-zero pair and a transverse symplectic scaling retain the four columns. Their limit depends on $x$. A separate finite-cut calculation keeps the logarithmic group wave number fixed. These conventions address genuinely different families of waves.

## 4. Physical tests and sign checks

A bounded entrance with argument one gives a nonzero central clock-referenced signal. The entrance tuple is fixed **before** propagating the free comparison. Its contribution is smaller by three powers of the wave number in the upper bound. This rules out attributing the central signal entirely to a long incoming Kasner interval.

In a second experiment we used two scale-free Weyl ratios on common curvature levels. Holding the entry argument at one half is essential when evaluating the sine and cosine there. A relative sign change of the orientation flips the signed measurements. The signed ratios use phases aligned along the background normals. We checked the distinction between first varying a fixed representative and differentiating a moving one.

An early numerical implementation used a multiple of the transverse solution. That factor cancels from the ratios but changes the absolute gradient. The distributed check uses $V=-Y_m/C_m$ throughout. A coordinate calculation and a separate calculation from the spatial connection give consistency tests. The symbolic check verifies all 18 electric and magnetic entries, including the twist terms.

At symmetric cuts the contrast gain and the local gradient differ by an additional redshift factor. Moving the observation earlier exhibits local growth. In the nonlinear construction the admissible amplitude depends on the window. Taking it uniformly positive without a new estimate would invalidate the inference.

## 5. Formal closure and review

The formal work progressed from the exact profile and the ambient energy estimate to constrained interior propagators, simultaneous frequency control, the two real-background experiments and the unreduced lift. In particular, a representative with vanishing speed variation on every cut need not satisfy the original differential equations. Integrating its missing gauge coefficient constructs one trajectory on the entire closed interval.

Separate reviews addressed the spacetime geometry, endpoint algebra, gauge arguments, projected curvature, signs, and the agreement of the fixed-strength proposition with the quantified Lean types. The formal audit and its limitations are recorded in [VERIFICATION.md](VERIFICATION.md). These are internal technical checks. External peer review has not taken place.

The study stops at one passage. It makes no propagation claim about a fixed wave across infinitely many returns.
