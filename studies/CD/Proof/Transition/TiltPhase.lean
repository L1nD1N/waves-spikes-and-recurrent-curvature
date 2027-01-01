module
public import Transition.TiltGauge

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # Matched conformal clock and nonzero Fourier frequencies

Write R for the matched conformal radius and L for the spatial translation.
Their derivatives are R′ = −c/(1−ε²), L′ = cε/(1−ε²). The complex multiplier
p of a Fourier amplitude has derivative p′ = ωL′p, where ω = iκ. -/

namespace Base
variable {K : Type*} [Field K] (a : Base K) (ω : K)

def shiftRate := a.c*a.e/(1-a.e^2)
def logRate (R : K) := a.c/((1-a.e^2)*R)
def matched (R : K) (z : Vec K) :=
  (ω*R) • J z + (a.logRate R)⁻¹ • a.lower ω z

theorem principal (z : Vec K) :
    unmix a.e ((ω*a.c) • J z) + (ω*a.shiftRate) • z =
      (ω*a.c/(1-a.e^2)) • J z := by
  funext i
  simp only [unmix, mix, J_smul, J_J, shiftRate, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- After applying the time-dependent translation and changing clock,
the complete principal term is ωR J. There is no frequency remainder. -/
theorem phase_rate (R p : K) (he : 1-a.e^2 ≠ 0) (hc : a.c ≠ 0) (hR : R ≠ 0)
    (z : Vec K) :
    (a.logRate R)⁻¹ • ((ω*a.shiftRate*p) • z + p • a.reduced ω z) =
      a.matched ω R (p • z) := by
  have H : (ω*a.shiftRate*p) • z + p • a.reduced ω z =
      p • ((ω*a.c/(1-a.e^2)) • J z + a.lower ω z) := by
    rw [← a.principal, reduced, smul_add, smul_add, smul_add]
    rw [mul_comm (ω*a.shiftRate), mul_smul]
    abel
  rw [H, matched, a.lower_smul, J_smul, smul_add, smul_add]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, logRate]
  field_simp

variable [CharZero K]

theorem matched_quotient (R p : K) (he : 1-a.e^2 ≠ 0) (hc : a.c ≠ 0) (hR : R ≠ 0)
    (hC : a.constraint = 0) (hd : a.denom ω ≠ 0) (hD : a.coeff ω ≠ 0)
    {m : Mode K} (hm : a.lin ω m = 0) :
    (a.logRate R)⁻¹ • ((ω*a.shiftRate*p) • a.f ω m + p • a.fDot ω m (a.rhs ω m)) =
      a.matched ω R (p • a.f ω m) := by
  rw [a.quotient_rate ω he hC hd hD hm, a.phase_rate ω R p he hc hR]

end Base

def freq (κ : ℝ) : ℂ := κ * Complex.I

namespace Base
variable (a : Base ℝ) (κ : ℝ)

def toComplex : Base ℂ := ⟨fun i => a.U i, a.c, a.h, a.N⟩

theorem toComplex_constraint : a.toComplex.constraint = (a.constraint : ℂ) := by
  simp [toComplex, constraint, M, dot, J, e]

theorem toComplex_tilt (he : 1-a.e^2 ≠ 0) : 1-a.toComplex.e^2 ≠ 0 := by
  change 1-((a.h : ℂ)*(a.c : ℂ))^2 ≠ 0
  exact_mod_cast (show 1-(a.h*a.c)^2 ≠ 0 from he)

theorem denom_im : (a.toComplex.denom (freq κ)).im = κ := by
  simp [toComplex, denom, freq, lam, div_eq_mul_inv]

theorem coeff_im : (a.toComplex.coeff (freq κ)).im = a.c*κ := by
  simp [toComplex, coeff, freq, e, div_eq_mul_inv]

theorem denom_ne (hk : κ ≠ 0) : a.toComplex.denom (freq κ) ≠ 0 := by
  intro H
  exact hk ((a.denom_im κ).symm.trans (congrArg Complex.im H))

theorem coeff_ne (hk : κ ≠ 0) (hc : a.c ≠ 0) : a.toComplex.coeff (freq κ) ≠ 0 := by
  intro H
  exact mul_ne_zero hc hk ((a.coeff_im κ).symm.trans (congrArg Complex.im H))

/-- The nonzero real frequency theorem needs no extra nonresonance hypothesis. -/
theorem four_mode (he : 1-a.e^2 ≠ 0) (hc : a.c ≠ 0) (hC : a.constraint = 0)
    (hk : κ ≠ 0) {m : Mode ℂ} (hm : a.toComplex.lin (freq κ) m = 0) :
    a.toComplex.fDot (freq κ) m (a.toComplex.rhs (freq κ) m) =
      a.toComplex.reduced (freq κ) (a.toComplex.f (freq κ) m) := by
  apply a.toComplex.quotient_rate _ (a.toComplex_tilt he) _
    (a.denom_ne κ hk) (a.coeff_ne κ hk hc) hm
  rw [toComplex_constraint, hC, Complex.ofReal_zero]

end Base

end Transition.Tilt
