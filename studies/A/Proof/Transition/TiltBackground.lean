module
public import Transition.TiltVI
public import Transition.TiltRecover

@[expose] public section
noncomputable section
namespace Transition.Tilt.VI

/-! # The real VI jet solves the tilted homogeneous system

The momentum and μ equations are proved with explicit errors in the two
vacuum constraints. The four-component evolution identity does not use
these constraints. -/

variable (q : VI) {c : ℝ}

set_option maxHeartbeats 800000 in
theorem constraint_residual (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    (q.base c).constraint = (3*q.d*q.momentum - q.a*q.G)/(q.d*q.delta) := by
  rw [Base.constraint, Base.M, q.base_e hc]
  simp [base, dot, J, U, num, N]
  field_simp
  unfold momentum G z delta
  ring_nf
  rw [rho_sq]
  ring

set_option maxHeartbeats 800000 in
theorem mu_residual (c : ℝ) (hΔ : q.delta ≠ 0) :
    q.muDot - (q.base c).M =
      ((q.d^2+q.a^2)*q.G - 6*q.d*q.a*q.momentum)/q.delta^2 := by
  simp [muDot, Base.M, base, dot, U, num, N]
  field_simp
  unfold momentum G deltaPrime delta prime z S
  ring_nf
  rw [rho_sq]
  ring

set_option maxHeartbeats 1800000 in
theorem mixed_rate (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    mix (q.base c).e q.Udot = F q.U q.N := by
  rw [q.base_e hc]
  funext i
  fin_cases i <;> simp [mix, J, F, N, U, Udot, num, numPrime] <;>
    field_simp <;> unfold deltaPrime delta prime S z
  · ring_nf
    rw [rho_sq]
    ring
  all_goals ring

theorem on_shell (hc : c ≠ 0) (hG : q.G = 0) (hJ : q.momentum = 0) (hr : q.r ≠ 0) :
    (q.base c).constraint = 0 ∧ q.muDot = (q.base c).M ∧
    q.Udot = (q.base c).B ∧ q.Ndot = 2*q.N*(q.base c).M ∧
    q.logSpeedDot = (q.base c).lam ∧ q.U 2 + (q.base c).e*(q.U 0+4) = 0 := by
  obtain ⟨hd,hΔ⟩ := q.timelike hG hJ hr
  have he : 1-(q.base c).e^2 ≠ 0 := by
    rw [q.tilt_sq hc hd.ne']
    exact div_ne_zero hΔ.ne' (pow_ne_zero _ hd.ne')
  have hm := q.mu_residual c hΔ.ne'
  rw [hG,hJ,mul_zero,mul_zero,sub_zero,zero_div,sub_eq_zero] at hm
  refine ⟨?_, hm, ?_, ?_, q.speed_eq c hd.ne' hΔ.ne', q.shear_tilt hc hd.ne' hΔ.ne'⟩
  · rw [q.constraint_residual hc hd.ne' hΔ.ne', hG, hJ, mul_zero, mul_zero, sub_zero, zero_div]
  · have H := q.mixed_rate hc hd.ne' hΔ.ne'
    change _ = unmix (q.base c).e (F q.U q.N)
    rw [←H, unmix_mix _ _ he]
  · rw [q.strength_rate hΔ.ne',hm]

/-- At every such real VI return the complex gauge reduction is valid for
each nonzero real frequency. -/
theorem four_mode (hc : c ≠ 0) (hG : q.G = 0) (hJ : q.momentum = 0) (hr : q.r ≠ 0)
    {κ : ℝ} (hk : κ ≠ 0) {m : Mode ℂ}
    (hm : (q.base c).toComplex.lin (freq κ) m = 0) :
    (q.base c).toComplex.fDot (freq κ) m ((q.base c).toComplex.rhs (freq κ) m) =
      (q.base c).toComplex.reduced (freq κ) ((q.base c).toComplex.f (freq κ) m) := by
  obtain ⟨hd,hΔ⟩ := q.timelike hG hJ hr
  apply (q.base c).four_mode κ _ hc (q.on_shell hc hG hJ hr).1 hk hm
  rw [q.tilt_sq hc hd.ne']
  exact div_ne_zero hΔ.ne' (pow_ne_zero _ hd.ne')

end Transition.Tilt.VI
