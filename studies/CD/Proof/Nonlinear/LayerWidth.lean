module

public import Nonlinear.LayerLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two uniform bounds for the integrated model radius about any
reference time s. The bounds depend only on m,M and r(s). An arbitrary
endpoint error in Γ is kept separately in the width formula. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Set

def width (Γ : ℝ → ℝ) (D t : ℝ) := exp (-Γ t) / D

theorem log_width (Γ : ℝ → ℝ) {D : ℝ} (hD : 0 < D) (t : ℝ) :
    log (1 / width Γ D t) = Γ t + log D := by
  rw [width, one_div, log_inv, log_div (exp_pos _).ne' hD.ne', log_exp]
  ring

theorem width_rate {Γ : ℝ → ℝ} {D t r : ℝ} (hD : 0 < D) (d : HasDerivAt Γ r t) :
    HasDerivAt (fun s => log (1 / width Γ D s)) r t := by
  simp_rw [log_width Γ hD]
  exact d.add_const _

private theorem constant {s t : ℝ} {F : ℝ → ℝ}
    (d : ∀ u ∈ uIcc s t, HasDerivAt F 0 u) : F t = F s := by
  have hc : ∀ u ∈ uIcc s t, F u = F (min s t) :=
    constant_of_has_deriv_right_zero
      (fun u hu => (d u hu).continuousAt.continuousWithinAt)
      (fun u hu => (d u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
  exact (hc t right_mem_uIcc).trans (hc s left_mem_uIcc).symm

private theorem subRight {x y z : ℝ} (h : x ≤ y) : x - z ≤ y - z := sub_le_sub h le_rfl

namespace Pulse
variable {r Γ : ℝ → ℝ} {m M s t : ℝ} (h : Pulse r Γ m M s t)
    (hi : ∀ u ∈ uIcc s t, r u ∈ Ioo m M)
include h hi

theorem increasing : StrictMonoOn r (uIcc s t) := by
  refine strictMonoOn_of_deriv_pos (convex_uIcc _ _)
    (fun u hu => (h.radial u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  have hu' := interior_subset hu
  rw [(h.radial u hu').deriv]
  exact div_pos (mul_pos (mul_pos (h.pos u hu') (sub_pos.mpr (hi u hu').1))
    (sub_pos.mpr (hi u hu').2)) (by norm_num)

theorem early_identity :
    m * (t - s) - (Γ t - Γ s) = (2/M) * (log (M/r t - 1) - log (M/r s - 1)) := by
  have hM : 0 < M := by linarith [h.pair.high]
  let F := fun u => m * u - Γ u - 2/M * log (M/r u - 1)
  have d (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt F 0 u := by
    have hr := h.pos u hu
    have hne := sub_pos.mpr ((one_lt_div hr).mpr (hi u hu).2)
    have dl := ((((hasDerivAt_const u M).fun_div (h.radial u hu) hr.ne').sub_const 1).log hne.ne')
    apply ((((hasDerivAt_id' u).const_mul m).fun_sub (h.integrated u hu)).fun_sub
      (dl.const_mul (2/M))).congr_deriv
    have h₁ := sub_pos.mpr (hi u hu).2
    field_simp
    ring
  have he := constant d
  dsimp only [F] at he
  linear_combination he

theorem late_identity :
    M * (t - s) - (Γ t - Γ s) = (2/m) * (log (1 - m/r t) - log (1 - m/r s)) := by
  have hm := h.pair.pos
  let F := fun u => M * u - Γ u - 2/m * log (1 - m/r u)
  have d (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt F 0 u := by
    have hr := h.pos u hu
    have hne := sub_pos.mpr ((div_lt_one hr).mpr (hi u hu).1)
    have dl := ((((hasDerivAt_const u m).fun_div (h.radial u hu) hr.ne').const_sub 1).log hne.ne')
    apply ((((hasDerivAt_id' u).const_mul M).fun_sub (h.integrated u hu)).fun_sub
      (dl.const_mul (2/m))).congr_deriv
    have h₁ := sub_pos.mpr (hi u hu).1
    field_simp
    ring
  have he := constant d
  dsimp only [F] at he
  linear_combination he

theorem early_bound (ht : t ≤ s) :
    m * (t - s) - (Γ t - Γ s) ∈
      Icc 0 (2/M * (log (M/m - 1) - log (M/r s - 1))) := by
  have hm := h.pair.pos
  have hM : 0 < M := by linarith [h.pair.high]
  have hr := h.pos t right_mem_uIcc
  have hd := h.pos s left_mem_uIcc
  have h₁ := sub_pos.mpr ((one_lt_div hd).mpr (hi s left_mem_uIcc).2)
  have h₂ := sub_pos.mpr ((one_lt_div hr).mpr (hi t right_mem_uIcc).2)
  have ord := (h.increasing hi).monotoneOn right_mem_uIcc left_mem_uIcc ht
  have hc := (show 0 ≤ 2/M from (div_pos (by norm_num) hM).le)
  rw [h.early_identity hi]
  exact ⟨mul_nonneg hc (sub_nonneg.mpr (log_le_log h₁
    (subRight (div_le_div_of_nonneg_left hM.le hr ord)))),
    mul_le_mul_of_nonneg_left (subRight (log_le_log h₂
      (subRight (div_le_div_of_nonneg_left hM.le hm
        (hi t right_mem_uIcc).1.le)))) hc⟩

theorem late_bound (ht : s ≤ t) :
    M * (t - s) - (Γ t - Γ s) ∈ Icc 0 (2/m * (0 - log (1 - m/r s))) := by
  have hm := h.pair.pos
  have hr := h.pos t right_mem_uIcc
  have hd := h.pos s left_mem_uIcc
  have h₁ := sub_pos.mpr ((div_lt_one hd).mpr (hi s left_mem_uIcc).1)
  have h₂ := sub_pos.mpr ((div_lt_one hr).mpr (hi t right_mem_uIcc).1)
  have ord := (h.increasing hi).monotoneOn left_mem_uIcc right_mem_uIcc ht
  have hc := (show 0 ≤ 2/m from (div_pos (by norm_num) hm).le)
  rw [h.late_identity hi]
  exact ⟨mul_nonneg hc (sub_nonneg.mpr (log_le_log h₁
    (sub_le_sub le_rfl (div_le_div_of_nonneg_left hm.le hd ord)))),
    mul_le_mul_of_nonneg_left (subRight
      (log_nonpos h₂.le (sub_le_self _ (div_nonneg hm.le hr.le)))) hc⟩

end Pulse

def twoSlopes (m M u : ℝ) := m * u + (M - m) * max u 0
def allowance (m M r : ℝ) :=
  max (2/M * (log (M/m - 1) - log (M/r - 1))) (2/m * (0 - log (1 - m/r)))

/-- The actual width may use a different primitive Γ. The single error
term is an assumed bound for the change in Γ minus that in the model G. -/
theorem two_rates {r Γ G : ℝ → ℝ} {m M s t D E : ℝ} (h : Pulse r G m M s t)
    (hi : ∀ u ∈ uIcc s t, r u ∈ Ioo m M)
    (hD : 0 < D) (herr : |(Γ t - Γ s) - (G t - G s)| ≤ E) :
    |log (1 / width Γ D t) - log (1 / width Γ D s) - twoSlopes m M (t - s)| ≤
      E + allowance m M (r s) := by
  have bound : twoSlopes m M (t-s) - (G t - G s) ∈ Icc 0 (allowance m M (r s)) := by
    rcases le_total t s with he|hl
    · rw [twoSlopes, max_eq_right (sub_nonpos.mpr he), mul_zero, add_zero]
      have h' := h.early_bound hi he
      exact ⟨h'.1, h'.2.trans (le_max_left _ _)⟩
    · rw [twoSlopes, max_eq_left (sub_nonneg.mpr hl),
        show m * (t-s) + (M-m) * (t-s) = M * (t-s) by ring]
      have h' := h.late_bound hi hl
      exact ⟨h'.1, h'.2.trans (le_max_right _ _)⟩
  rw [log_width Γ hD, log_width Γ hD]
  obtain ⟨h₁,h₂⟩ := abs_le.mp herr
  exact abs_le.mpr ⟨by linarith [bound.2], by linarith [bound.1, bound.2]⟩

end Nonlinear.Layer
