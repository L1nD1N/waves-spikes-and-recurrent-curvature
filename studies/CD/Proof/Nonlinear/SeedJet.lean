module

public import Nonlinear.SeedFields

/-! Differentiate the seed along an arbitrary curve tangent to αD+βE.
In the coordinates (τ,θ) its velocities are (α−βσ)/γ and βσ, with
γ = Δ/d and σ = a/d. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Transition.Tilt Ehlers

private theorem seed_velocity_twist {q : VI} (h : Repeated.Interior q)
    (α β P H : ℝ) :
    P * (-4 * (β * (Repeated.tilt q).c - q.a^2/q.d *
      ((α - β * (Repeated.tilt q).c) / Repeated.pace q))) *
        (-(Real.sqrt 3 / 2) * H * q.b / q.a) +
      P * (2 * Real.sqrt 3 * H * q.n *
        ((α - β * (Repeated.tilt q).c) / Repeated.pace q)) =
    P * H * (α * q.U 3 + β * q.U 1) := by
  have ha := h.a.ne'
  have hd := h.d.ne'
  have hΔ := h.delta.ne'
  simp [Repeated.tilt, Repeated.pace, VI.U, VI.num, VI.rho]
  field_simp
  unfold VI.delta
  ring

private theorem seed_velocity_height {q : VI} (h : Repeated.Interior q)
    (α β P H : ℝ) :
    P * (-4 * (β * (Repeated.tilt q).c - q.a^2/q.d *
      ((α - β * (Repeated.tilt q).c) / Repeated.pace q))) * H +
      P * (-2 * (1 + q.x) * H *
        ((α - β * (Repeated.tilt q).c) / Repeated.pace q)) =
    P * H * (α * q.U 0 + β * q.U 2) := by
  have hd := h.d.ne'
  have hΔ := h.delta.ne'
  simp [Repeated.tilt, Repeated.pace, VI.U, VI.num]
  field_simp
  unfold VI.delta
  ring

variable (x : Bianchi32.Data)

/-- The time derivatives of both metric logarithms. -/
theorem seed_mu_deriv (t : ℝ) :
    HasDerivAt (fun s => Real.log (seedBase x s).N / 2)
      (seedPace x t * (seedBase x t).M) t := by
  have hn := (seedBase_N_pos x t).ne'
  apply (((seedBase_N_deriv x t).log hn).div_const 2).congr_deriv
  field_simp

theorem seed_l_deriv (t : ℝ) :
    HasDerivAt (fun s => Real.log (seedBase x s).c)
      (seedPace x t * (seedBase x t).lam) t := by
  have hc := (seedBase_c_pos x t).ne'
  apply ((seedBase_c_deriv x t).log hc).congr_deriv
  field_simp

theorem seed_jet (α β : ℝ) {τ θ : ℝ → ℝ}
    (hτ : HasDerivAt τ ((α - β * (seedBase x (τ 0)).c) / seedPace x (τ 0)) 0)
    (hθ : HasDerivAt θ (β * (seedBase x (τ 0)).c) 0) :
    Jet (fun r => seedFields x (τ r) (θ r))
      (α * V (seedBase x (τ 0)).U + β * T (seedBase x (τ 0)).U)
      ((α - β * (seedBase x (τ 0)).c) • (seedBase x (τ 0)).B)
      ((α - β * (seedBase x (τ 0)).c) * (seedBase x (τ 0)).M) := by
  have hp := (seedPace_pos x (τ 0)).ne'
  have he := ((hθ.sub ((seedPhase_deriv x (τ 0)).comp 0 hτ)).const_mul (-4)).exp
  refine Jet.of_parts ?_ ?_ ?_ ?_
  · apply ((seedBase_U_deriv x (τ 0)).scomp 0 hτ).congr_deriv
    rw [smul_smul, div_mul_cancel₀ _ hp]
  · apply (he.mul ((seedTwist_deriv x (τ 0)).comp 0 hτ)).congr_deriv
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, V, T]
    exact seed_velocity_twist (seedInterior x (τ 0)) α β
      (Real.exp (-4 * (θ 0 - seedPhase x (τ 0)))) (seedHeight x (τ 0))
  · apply (he.mul ((seedHeight_deriv x (τ 0)).comp 0 hτ)).congr_deriv
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, V, T]
    exact seed_velocity_height (seedInterior x (τ 0)) α β
      (Real.exp (-4 * (θ 0 - seedPhase x (τ 0)))) (seedHeight x (τ 0))
  · apply ((seed_mu_deriv x (τ 0)).comp 0 hτ).congr_deriv
    field_simp

end Nonlinear
