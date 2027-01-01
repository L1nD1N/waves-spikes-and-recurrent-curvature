module
public import Repeated.Optics
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt

/-! # Intrinsic observations on a level of the logarithmic area gradient

We use the group coordinate (h = 1). The full mode m contains (δU, δμ, δ log c).
The primitive δP comes from the Fourier reconstruction constraint. We first vary
the level clock χ and the tilt V = −Eχ/Dχ before removing any spatial gauge.
On the background V = e, Dχ = rate, Eχ = −e rate, and D V = λ e.
The four observations are the fixed-level variations of X, W, μ and log |V|.
The sign of W is fixed by the local choice of oriented frame.
-/

section Cut
variable (a : Base ℂ) (w : ℂ)

/-- The clock is P + 3s − 2μ up to a constant for fixed twists. -/
def clockVariation (m : Mode ℂ) := a.pRead w m - 2*m.2.1

/-- Minus the displacement of the cut in tilted time. -/
def clockShift (m : Mode ℂ) := clockVariation a w m / rate a

/-- Variation of Eχ. The argument x is the variation of Dχ.
The last term comes from the variation of c in the operator E. -/
def spatialJet (m : Mode ℂ) (x : ℂ) :=
  w*a.c*clockVariation a w m - a.e*x - a.e*m.2.2*rate a

/-- Quotient rule for V = −Eχ/Dχ at the undisplaced point. -/
def tiltJet (m : Mode ℂ) (x : ℂ) :=
  (-(spatialJet a w m x)*rate a - (a.e*rate a)*x) / (rate a)^2

/-- The area tilt is measured relatively and at fixed χ. -/
def fixedTilt (m : Mode ℂ) (x : ℂ) :=
  (tiltJet a w m x - a.lam*a.e*clockShift a w m)/a.e

/-- The unknown variation of Dχ cancels between numerator and denominator. -/
theorem fixedTilt_eq (hh : a.h = 1) (hc : a.c ≠ 0) (hχ : rate a ≠ 0)
    (m : Mode ℂ) (x : ℂ) :
    fixedTilt a w m x = m.2.2 - (w+a.lam)*clockShift a w m := by
  simp only [fixedTilt, tiltJet, spatialJet, clockShift, Base.e, hh, one_mul]
  field_simp
  ring

/-- The four complex coefficients before any choice of lift. -/
def fixedReadout (m : Mode ℂ) (x : ℂ) : Wave :=
  let T := clockShift a w m
  ![m.1 0 - a.B 0*T, m.1 3 - a.B 3*T, m.2.1 - a.M*T, fixedTilt a w m x]

/-- On the spatial relabeling line the primitive has variation X + 4. -/
theorem primitive_relabel (hh : a.h = 1) (hc : a.c ≠ 0) (hw : w ≠ 0)
    (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (m : Mode ℂ) (r : ℂ) :
    a.pRead w (m - r • a.line w) = a.pRead w m - r*(a.U 0+4) := by
  have hb : a.B 2 + a.e*a.B 0 = a.lam*a.U 2 := congrFun (a.mix_B he) 2
  have hl : a.pData (a.line w) = w*a.c*(a.U 0+4) := by
    simp only [Base.pData, Base.line, Base.denom, hh, one_smul, one_mul]
    rw [show a.e = a.c by rw [Base.e, hh, one_mul]] at hz hb ⊢
    linear_combination hb - w*hz
  have hsub : a.pData (m - r • a.line w) = a.pData m - r*a.pData (a.line w) := by
    simp only [Base.pData, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Base.pRead, hsub, hl, Base.pRead]
  field_simp

/-- A spatial pullback changes the clock shift by its own coefficient. -/
theorem shift_relabel (hh : a.h = 1) (hc : a.c ≠ 0) (hw : w ≠ 0)
    (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hχ : rate a ≠ 0) (m : Mode ℂ) (r : ℂ) :
    clockShift a w (m - r • a.line w) = clockShift a w m - r := by
  simp only [clockShift, clockVariation, primitive_relabel a w hh hc hw he hz]
  simp only [Prod.snd_sub, Prod.fst_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Base.line, hh, one_mul]
  field_simp
  unfold rate
  ring

/-- The shift of the level cancels all four changes from the pullback.
The value of δ(Dχ) can be different in the two gauges. -/
theorem fixedReadout_relabel (hh : a.h = 1) (hc : a.c ≠ 0) (hw : w ≠ 0)
    (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hχ : rate a ≠ 0) (m : Mode ℂ) (r x x' : ℂ) :
    fixedReadout a w (m - r • a.line w) x' = fixedReadout a w m x := by
  simp only [fixedReadout, fixedTilt_eq a w hh hc hχ, shift_relabel a w hh hc hw he hz hχ]
  funext i
  fin_cases i <;> simp [Base.line, Base.denom, hh] <;> ring

/-- The standard lift gives the output tuple in the transport theorem. -/
theorem fixedReadout_lift (hh : a.h = 1) (hc : a.c ≠ 0) (hχ : rate a ≠ 0)
    (f : Wave) (x : ℂ) :
    fixedReadout a w (a.lift w f) x = outputs a w f := by
  simp [fixedReadout, fixedTilt_eq a w hh hc hχ, clockShift, clockVariation, Base.lift,
    Base.pRead, Base.pData, outputs]
  ring

/-- Every solution of the momentum constraint gives the same observations
as its projected mode. The representative need only be chosen on this cut. -/
theorem fixedReadout_eq (hh : a.h = 1) (hc : a.c ≠ 0) (hw : w ≠ 0)
    (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hχ : rate a ≠ 0) (hC : a.constraint = 0) (hd : a.denom w ≠ 0)
    (hD : a.coeff w ≠ 0) (m : Mode ℂ) (hm : a.lin w m = 0) (x : ℂ) :
    fixedReadout a w m x = outputs a w (a.f w m) := by
  rw [← fixedReadout_relabel a w hh hc hw he hz hχ m (m.2.2/a.denom w) x 0,
    ← Base.remove, a.remove_lift w he hC hd hD hm, fixedReadout_lift a w hh hc hχ]

end Cut

section Signals

/-- A real first variation on a χ level as a function of its log-area coordinate. -/
def realSignal (k : ℝ) (z : ℂ) (s : ℝ) : ℝ := (Complex.exp (freq k*s)*z).re

theorem deriv_realSignal (k : ℝ) (z : ℂ) :
    deriv (realSignal k z) = realSignal k (freq k*z) := by
  funext s
  have H := (((hasDerivAt_id' (s : ℂ)).const_mul (freq k)).cexp.mul_const z).real_of_complex
  unfold realSignal
  simpa only [mul_one, mul_assoc] using H.deriv

/-- Recover a complex coefficient from the two real derivatives at one event.
The exponential removes the known phase of this event in the chosen origin. -/
def jetDecode (k s : ℝ) (y : ℝ → ℝ) : ℂ :=
  (((-deriv (deriv y) s/k^2 : ℝ) : ℂ) + ((-deriv y s/k : ℝ) : ℂ)*Complex.I) /
    Complex.exp (freq k*s)

private theorem quadratures {k : ℝ} (hk : k ≠ 0) (z : ℂ) :
    (((-(freq k*(freq k*z)).re/k^2 : ℝ) : ℂ) +
      ((-(freq k*z).re/k : ℝ) : ℂ)*Complex.I) = z := by
  apply Complex.ext <;>
    simp only [freq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;>
    field_simp <;> ring

/-- The two derivatives detect both quadratures at every phase. -/
theorem jetDecode_realSignal {k : ℝ} (hk : k ≠ 0) (s : ℝ) (z : ℂ) :
    jetDecode k s (realSignal k z) = z := by
  rw [jetDecode, deriv_realSignal, deriv_realSignal, div_eq_iff (Complex.exp_ne_zero _)]
  simp only [realSignal]
  rw [mul_comm z, mul_left_comm (Complex.exp _) (freq k) (freq k*z),
    mul_left_comm (Complex.exp _) (freq k) z]
  exact quadratures hk _

/-- A single real perturbation gives four real functions on the level. -/
def intrinsicSignals (a : Base ℂ) (k : ℝ) (m : Mode ℂ) (x : ℂ) (i : Fin 4) :=
  realSignal k (fixedReadout a (freq k) m x i)

/-- The real first and second spatial derivatives at any point recover the exact
observable of the quotient evolution, for every lift satisfying momentum. -/
theorem real_intrinsic_readout (a : Base ℝ) {k : ℝ} (hk : k ≠ 0)
    (hh : a.h = 1) (hc : a.c ≠ 0) (he : 1 - a.e^2 ≠ 0)
    (hz : a.U 2 + a.e*(a.U 0+4) = 0) (hχ : rate a.toComplex ≠ 0)
    (hC : a.constraint = 0) (m : Mode ℂ) (hm : a.toComplex.lin (freq k) m = 0)
    (x : ℂ) (s : ℝ) :
    (fun i => jetDecode k s (intrinsicSignals a.toComplex k m x i)) =
      outputs a.toComplex (freq k) (a.toComplex.f (freq k) m) := by
  have hh' : a.toComplex.h = 1 := by simp [Base.toComplex, hh]
  have hw : freq k ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have hz' : a.toComplex.U 2 + a.toComplex.e*(a.toComplex.U 0+4) = 0 := by
    simpa [Base.toComplex, Base.e] using congrArg Complex.ofReal hz
  have hC' : a.toComplex.constraint = 0 := by
    rw [Base.toComplex_constraint, hC, Complex.ofReal_zero]
  rw [← fixedReadout_eq a.toComplex (freq k) hh' (Complex.ofReal_ne_zero.mpr hc)
    hw (a.toComplex_tilt he) hz' hχ hC' (a.denom_ne k hk) (a.coeff_ne k hk hc) m hm x]
  funext i
  exact jetDecode_realSignal hk s _

end Signals

end Repeated
