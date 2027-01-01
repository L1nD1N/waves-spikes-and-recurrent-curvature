module

public import Nonlinear.LayerProjection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact gradient kernel for the scalar radial model. The level interval
may extend in either direction. A separate estimate will control shifts
of the point at which the radius is normalized. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Set

/-- Fixed incoming and outgoing radii, with the incoming one below 1. -/
structure Pair (m M : ℝ) : Prop where
  pos : 0 < m
  low : m < 1
  product : m * M = 4

namespace Pair
variable {m M : ℝ} (h : Pair m M)
include h

theorem reflected : M = 4/m := (eq_div_iff h.pos.ne').mpr ((mul_comm _ _).trans h.product)

theorem high : 4 < M := by
  rw [h.reflected]
  apply (lt_div_iff₀ h.pos).mpr
  linarith [h.low]

theorem gap : 0 < M - m := by linarith [h.low, h.high]
theorem level : 0 < m + M + 2 := by linarith [h.pos, h.high]

end Pair

/-- The unforced model hypotheses on the closed interval joining s to t.
The radial and clock equations are hypotheses at every point of the
interval, including the endpoints. -/
structure Pulse (r Γ : ℝ → ℝ) (m M s t : ℝ) : Prop where
  pair : Pair m M
  pos : ∀ u ∈ uIcc s t, 0 < r u
  radial : ∀ u ∈ uIcc s t, HasDerivAt r (r u * (r u - m) * (M - r u) / 2) u
  integrated : ∀ u ∈ uIcc s t, HasDerivAt Γ (r u) u

private theorem fixed_projection {r Γ : ℝ → ℝ} {m M s t : ℝ}
    (prod : m * M = 4) (pos : ∀ u ∈ uIcc s t, 0 < r u)
    (radial : ∀ u ∈ uIcc s t, HasDerivAt r (r u * (r u - m) * (M - r u) / 2) u)
    (integrated : ∀ u ∈ uIcc s t, HasDerivAt Γ (r u) u) :
    exp (2 * ((Γ t - Γ s) - (t - s))) * (m / r t - 1) =
      exp ((2 - m/2) * (Γ t - Γ s)) * (m / r s - 1) := by
  let F := projection (fun _ => m) r Γ s
  have der (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt F 0 u := by
    have d := projection_rate (q := fun _ => m) (M := M) (f := 0) s (pos u hu) prod
      ((radial u hu).congr_deriv (by rw [add_zero])) (integrated u hu) (hasDerivAt_const u m)
    simpa only [source, zero_mul, mul_zero, zero_div, sub_self] using d
  have const : ∀ u ∈ uIcc s t, F u = F (min s t) :=
    constant_of_has_deriv_right_zero
      (fun u hu => (der u hu).continuousAt.continuousWithinAt)
      (fun u hu => (der u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  have he := (const t right_mem_uIcc).trans (const s left_mem_uIcc).symm
  simp only [F, projection, sub_self, mul_zero, zero_div, exp_zero, one_mul] at he
  rw [← he, ← mul_assoc, ← exp_add]
  congr 2
  ring

def A₁ (m M : ℝ) := (M - 4) / (2 * (m + M + 2))
def A₂ (m M : ℝ) := (4 - m) / (2 * (m + M + 2))
def kernel (m M u : ℝ) :=
  (A₂ m M * exp (-A₁ m M * u) + A₁ m M * exp (A₂ m M * u)) / (A₁ m M + A₂ m M)

def shifted (m M r u : ℝ) :=
  ((4/r - m) * exp (-A₁ m M * u) + (M - 4/r) * exp (A₂ m M * u)) / (M - m)

namespace Pair
variable {m M : ℝ} (h : Pair m M)
include h

theorem A₁_pos : 0 < A₁ m M :=
  div_pos (sub_pos.mpr h.high) (mul_pos (by norm_num) h.level)
theorem A₂_pos : 0 < A₂ m M :=
  div_pos (by linarith [h.low]) (mul_pos (by norm_num) h.level)

theorem kernel_pos (u : ℝ) : 0 < kernel m M u :=
  div_pos (add_pos (mul_pos h.A₂_pos (exp_pos _)) (mul_pos h.A₁_pos (exp_pos _)))
    (add_pos h.A₁_pos h.A₂_pos)

theorem kernel_eq (u : ℝ) : kernel m M u = shifted m M 1 u := by
  have hp := add_pos h.A₁_pos h.A₂_pos
  have hg := h.gap
  have hl := h.level
  rw [kernel, shifted, div_one]
  apply (div_eq_div_iff hp.ne' hg.ne').mpr
  unfold A₁ A₂
  field_simp
  ring

theorem shifted_eq (r G : ℝ) :
    shifted m M r ((m + M + 2) * G) =
      ((4 / r - m) * exp ((2 - M/2) * G) + (M - 4 / r) * exp ((2 - m/2) * G)) /
        (M - m) := by
  have hl := h.level
  have h₁ : -A₁ m M * ((m + M + 2) * G) = (2 - M/2) * G := by
    unfold A₁
    field_simp
    ring
  have h₂ : A₂ m M * ((m + M + 2) * G) = (2 - m/2) * G := by
    unfold A₂
    field_simp
    ring
  rw [shifted, h₁, h₂]

end Pair

namespace Pulse
variable {r Γ : ℝ → ℝ} {m M s t : ℝ} (h : Pulse r Γ m M s t)
include h

theorem shifted_law :
    exp (2 * ((Γ t - Γ s) - (t - s))) =
      shifted m M (r s) ((m + M + 2) * (Γ t - Γ s)) := by
  have hm := fixed_projection h.pair.product h.pos h.radial h.integrated
  have hM := fixed_projection (m := M) (M := m)
    ((mul_comm _ _).trans h.pair.product) h.pos
    (fun u hu => (h.radial u hu).congr_deriv (by ring)) h.integrated
  rw [h.pair.shifted_eq]
  apply (eq_div_iff h.pair.gap.ne').mpr
  rw [← h.pair.product]
  linear_combination m * hM - M * hm

/-- Exact normalized two-exponential law at the crossing r = 1. -/
theorem gradient_law (center : r s = 1) :
    exp (2 * ((Γ t - Γ s) - (t - s))) =
      kernel m M ((m + M + 2) * (Γ t - Γ s)) := by
  rw [h.shifted_law, center, h.pair.kernel_eq]

end Pulse
end Nonlinear.Layer
