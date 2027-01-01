module

public import Nonlinear.LayerLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The minimum and the uniform relative normalization error of the
model kernel on an arbitrary range of levels. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Set
namespace Pair
variable {m M : ℝ} (h : Pair m M)
include h

theorem kernel_zero : kernel m M 0 = 1 := by
  rw [kernel, mul_zero, mul_zero, exp_zero, mul_one, mul_one, add_comm (A₂ m M)]
  exact div_self (add_pos h.A₁_pos h.A₂_pos).ne'

omit h in
theorem kernel_rate (u : ℝ) :
    HasDerivAt (kernel m M) (A₁ m M * A₂ m M *
      (exp (A₂ m M * u) - exp (-A₁ m M * u)) / (A₁ m M + A₂ m M)) u := by
  have du := hasDerivAt_id' u
  apply ((((du.const_mul (-A₁ m M)).exp.const_mul (A₂ m M)).fun_add
    ((du.const_mul (A₂ m M)).exp.const_mul (A₁ m M))).div_const _).congr_deriv
  ring

theorem kernel_before : StrictAntiOn (kernel m M) (Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _)
    (fun u _ => (kernel_rate (m := m) (M := M) u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Iic, mem_Iio] at hu
  rw [(kernel_rate (m := m) (M := M) u).deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos h.A₁_pos h.A₂_pos)
    (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_neg_right
      ((neg_neg_of_pos h.A₁_pos).trans h.A₂_pos) hu)))) (add_pos h.A₁_pos h.A₂_pos)

theorem kernel_after : StrictMonoOn (kernel m M) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun u _ => (kernel_rate (m := m) (M := M) u).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ici, mem_Ioi] at hu
  rw [(kernel_rate (m := m) (M := M) u).deriv]
  exact div_pos (mul_pos (mul_pos h.A₁_pos h.A₂_pos)
    (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_right
      ((neg_neg_of_pos h.A₁_pos).trans h.A₂_pos) hu)))) (add_pos h.A₁_pos h.A₂_pos)

theorem kernel_minimum {u : ℝ} (hu : u ≠ 0) : 1 < kernel m M u := by
  rw [← h.kernel_zero]
  rcases hu.lt_or_gt with he|hl
  · exact h.kernel_before he.le le_rfl he
  · exact h.kernel_after le_rfl hl.le hl

/-- Uniform in u, even for arbitrarily large displacements of the level.
For geometric use r is positive and close to 1. -/
theorem relative (r u : ℝ) :
    |shifted m M r u / kernel m M u - 1| ≤
      |4/r - 4| / min (4-m) (M-4) := by
  let x := exp (-A₁ m M * u)
  let y := exp (A₂ m M * u)
  let b := min (4-m) (M-4)
  have hx : 0 < x := exp_pos _
  have hy : 0 < y := exp_pos _
  have hb : 0 < b := lt_min (by linarith [h.low]) (sub_pos.mpr h.high)
  have denom : 0 < (4-m)*x + (M-4)*y :=
    add_pos (mul_pos (by linarith [h.low]) hx) (mul_pos (sub_pos.mpr h.high) hy)
  have ident : shifted m M r u / kernel m M u - 1 =
      (4/r - 4) * (x-y) / ((4-m)*x + (M-4)*y) := by
    have hg := h.gap
    rw [h.kernel_eq, shifted, shifted, div_one]
    change ((_ * x + _ * y) / (M - m)) / (((4-m)*x + (M-4)*y) / (M-m)) - 1 = _
    rw [div_div_div_cancel_right₀ hg.ne', eq_div_iff denom.ne', sub_mul,
      div_mul_cancel₀ _ denom.ne']
    ring
  have bnd : |x - y| * b ≤ (4-m)*x + (M-4)*y := calc
    _ ≤ (x + y) * b := mul_le_mul_of_nonneg_right
      (abs_le.mpr ⟨by linarith, by linarith⟩) hb.le
    _ = b*x + b*y := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hx.le)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le)
  rw [ident, abs_div, abs_of_pos denom, abs_mul, div_le_div_iff₀ denom hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left bnd (abs_nonneg _)

end Pair

theorem Pulse.relative_gradient {r Γ : ℝ → ℝ} {m M s t : ℝ} (h : Pulse r Γ m M s t) :
    |exp (2 * ((Γ t - Γ s) - (t - s))) / kernel m M ((m + M + 2) * (Γ t - Γ s)) - 1| ≤
      |4 / r s - 4| / min (4-m) (M-4) := by
  rw [h.shifted_law]
  exact h.pair.relative _ _

end Nonlinear.Layer
