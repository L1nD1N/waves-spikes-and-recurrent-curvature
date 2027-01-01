module
public import Transition.TiltChart
public import Transition.TiltInfrared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # The real VI background and the augmented modal interface

The main conclusion is a first-jet identity on every real constrained
interior background, for all nonzero real frequencies. The chart and
uniform bound are separate results with their own hypotheses.
-/

namespace Base
variable {K : Type*} [Field K] (a : Base K) (ω : K)

/-- Every admissible augmented datum comes from a constrained six-mode
datum at nonzero frequency and speed, by imposing l = 0. -/
theorem augment_section (hc : a.c ≠ 0) (hw : ω ≠ 0) {x : Aug K} (hx : a.Admissible ω x) :
    a.lin ω (x.1,x.2.1,0) = 0 ∧ a.augment ω (x.1,x.2.1,0) = x := by
  refine ⟨hx.1, ?_⟩
  have H := sub_eq_zero.mp hx.2
  simp [augment, f, b, ← H, mul_div_cancel_left₀ _ (mul_ne_zero hw hc)]

theorem matched_augmented (a : Base ℝ) (κ : ℝ) (R p : ℂ)
    (he : 1-a.e^2 ≠ 0) (hc : a.c ≠ 0) (hR : R ≠ 0) (hk : κ ≠ 0)
    (hz : a.U 2+a.e*(a.U 0+4) = 0) (hC : a.constraint = 0)
    {m : Mode ℂ} (hm : a.toComplex.lin (freq κ) m = 0) :
    let A := a.toComplex
    let ω := freq κ
    let x := A.augment ω m
    A.Admissible ω x ∧
    (A.logRate R)⁻¹ • (p • (A.augDot ω m (A.rhs ω m) + (ω*A.shiftRate) • x)) =
      A.augMatched ω R (p • x) := by
  have hC' : a.toComplex.constraint = 0 := by rw [toComplex_constraint,hC,Complex.ofReal_zero]
  have hz' : a.toComplex.U 2+a.toComplex.e*(a.toComplex.U 0+4) = 0 := by
    simpa [toComplex,e] using congrArg Complex.ofReal hz
  have hw : freq κ ≠ 0 := by
    intro H
    exact hk (by simpa [freq] using congrArg Complex.im H)
  have hc' : a.toComplex.c ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have he' := a.toComplex_tilt he
  have hd := a.denom_ne κ hk
  have hx := a.toComplex.admissible_augment _ he' hd hc' hw hC' hm
  refine ⟨hx,?_⟩
  rw [a.toComplex.augmented_rate _ he' hd hc' hw]
  exact a.toComplex.aug_matched _ R p he' hc' hR hz' hx

end Base

namespace VI
variable (q : VI) {c : ℝ}

/-- The interface pivot simplifies to a physical curvature coordinate. -/
theorem pivot_eq (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    (q.base c).pivot = 2*rho*q.n/q.d := by
  rw [Base.pivot,q.base_e hc]
  simp [base,U,num]
  field_simp
  unfold delta
  ring

theorem chart_regular (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0)
    (hn : q.n ≠ 0) (hw : q.d*q.n-q.a*q.b ≠ 0) :
    (q.base c).toComplex.U 3 ≠ 0 ∧ (q.base c).toComplex.pivot ≠ 0 := by
  have hρ : rho ≠ 0 := by unfold rho; positivity
  have H : (q.base c).toComplex.pivot = ((q.base c).pivot : ℂ) := by
    simp [Base.toComplex,Base.pivot,Base.e]
  rw [H]
  constructor
  · apply Complex.ofReal_ne_zero.mpr
    change 2*(rho*(q.d*q.n-q.a*q.b))/q.delta ≠ 0
    exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hρ hw)) hΔ
  · apply Complex.ofReal_ne_zero.mpr
    rw [q.pivot_eq hc hd hΔ]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hρ) hn) hd

/-- This bijection uses neither κ⁻¹ nor a positive lower bound for |κ|. -/
def interface (κ : ℝ) (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0)
    (hn : q.n ≠ 0) (hw : q.d*q.n-q.a*q.b ≠ 0) :
    {x : Aug ℂ // (q.base c).toComplex.Admissible (freq κ) x} ≃ Vec ℂ :=
  (q.base c).toComplex.interface (freq κ) (q.chart_regular hc hd hΔ hn hw).1
    (q.chart_regular hc hd hΔ hn hw).2

theorem matched_augmented (hc : c ≠ 0) (hG : q.G = 0) (hJ : q.momentum = 0)
    (hr : q.r ≠ 0) {κ : ℝ} (hk : κ ≠ 0) (R p : ℂ) (hR : R ≠ 0)
    {m : Mode ℂ} (hm : (q.base c).toComplex.lin (freq κ) m = 0) :
    let A := (q.base c).toComplex
    let ω := freq κ
    let x := A.augment ω m
    A.Admissible ω x ∧
    (A.logRate R)⁻¹ • (p • (A.augDot ω m (A.rhs ω m) + (ω*A.shiftRate) • x)) =
      A.augMatched ω R (p • x) := by
  obtain ⟨hd,hΔ⟩ := q.timelike hG hJ hr
  obtain ⟨hC,_,_,_,_,hz⟩ := q.on_shell hc hG hJ hr
  apply (q.base c).matched_augmented κ R p _ hc hR hk hz hC hm
  rw [q.tilt_sq hc hd.ne']
  exact div_ne_zero hΔ.ne' (pow_ne_zero _ hd.ne')

/-- Near a curvature wall, 12r² ≤ Δ implies |λ| ≥ 1/2. -/
theorem infrared_bound (c : ℝ) (hΔ : 0 < q.delta) (hr : 12*q.r^2 ≤ q.delta)
    {κ : ℝ} (hk : κ ≠ 0) :
    ‖(q.base c).toComplex.h/(q.base c).toComplex.denom (freq κ)‖ ≤ 2 := by
  have hN : q.N ≤ 1 := (div_le_iff₀ hΔ).2 (by simpa using hr)
  have hl : 1/2 ≤ |(q.base c).lam| := by
    change 1/2 ≤ |q.N/2-1|
    exact le_trans (by linarith : 1/2 ≤ -(q.N/2-1)) (neg_le_abs _)
  simpa using (q.base c).infrared_bound κ (1/2) hk (by norm_num) hl

end VI
end Transition.Tilt
