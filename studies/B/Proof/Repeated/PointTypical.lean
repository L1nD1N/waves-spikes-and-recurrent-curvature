module

public import Repeated.RealBase
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

namespace Repeated

open MeasureTheory Metric Filter
open scoped ENNReal

/-! A real observation has four output coordinates. Apply the volume estimate
on each bounded input ball before taking a countable exhaustion. -/

private theorem point_root {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx.le]

private theorem point_ball {P : ℕ → Mat} (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖)
    {R : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hvol : ∀ n : ℕ, 0 < ‖(P n).det‖ → ∀ r : ℝ, 0 < r →
      volume {v : Wave | ‖v‖ < R ∧ ‖point (P n) v‖ < r} ≤
        ENNReal.ofReal ((‖(P n).det‖)⁻¹ * r ^ 4) * C)
    {p : ℝ} (hp : 1 / 4 < p) :
    ∀ᵐ v : Wave ∂volume, ‖v‖ < R → ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) ^ (4 * p) * ‖point (P n) v‖ ^ 4 := by
  let w (n : ℕ) := (n : ℝ) ^ (4 * p)
  let r (n : ℕ) := Real.sqrt (Real.sqrt (‖(P n).det‖ / w n))
  let bad (n : ℕ) := {v : Wave | (0 < ‖(P n).det‖ ∧ 0 < w n) ∧
    ‖v‖ < R ∧ ‖point (P n) v‖ < r n}
  have hb (n : ℕ) : volume (bad n) ≤ ENNReal.ofReal ((w n)⁻¹) * C := by
    by_cases hn : 0 < ‖(P n).det‖ ∧ 0 < w n
    · have hq := div_pos hn.1 hn.2
      have hr : 0 < r n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)
      have hr4 : r n ^ 4 = ‖(P n).det‖ / w n := point_root hq
      have he : (‖(P n).det‖)⁻¹ * r n ^ 4 = (w n)⁻¹ := by
        rw [hr4, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hn.1.ne', one_mul]
      simpa only [bad, hn, true_and, he] using hvol n hn.1 (r n) hr
    · have hz : bad n = ∅ := Set.eq_empty_of_forall_notMem fun _ hv => hn hv.1
      simp [hz]
  have hs : Summable (fun n => (w n)⁻¹) := Real.summable_nat_rpow_inv.mpr (by linarith)
  have hsum : ∑' n, volume (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs.tsum_ofReal_ne_top hC
  filter_upwards [ae_eventually_notMem hsum] with v hv hR
  filter_upwards [hv, hP, eventually_gt_atTop 0] with n hn hd hn'
  have hw : 0 < w n := Real.rpow_pos_of_pos (by exact_mod_cast hn') _
  have hle : r n ≤ ‖point (P n) v‖ := le_of_not_gt fun h => hn ⟨⟨hd, hw⟩, hR, h⟩
  apply (div_le_iff₀' hw).mp
  exact (point_root (div_pos hd hw)).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4)

/-- The same full-measure set of incident waves works for every exponent above one fourth. -/
theorem ae_point_fourth {P : ℕ → Mat} (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖)
    (hvol : ∀ R : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℕ, 0 < ‖(P n).det‖ → ∀ r : ℝ, 0 < r →
      volume {v : Wave | ‖v‖ < R ∧ ‖point (P n) v‖ < r} ≤
        ENNReal.ofReal ((‖(P n).det‖)⁻¹ * r ^ 4) * C) :
    ∀ᵐ v : Wave ∂volume, ∀ p : ℝ, 1 / 4 < p → ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) ^ (4 * p) * ‖point (P n) v‖ ^ 4 := by
  have hall (m : ℕ) : ∀ᵐ v : Wave ∂volume, ∀ j : ℕ, ‖v‖ < (m : ℝ) → ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) ^ (4 * (1 / 4 + 1 / ((j : ℝ) + 1))) *
        ‖point (P n) v‖ ^ 4 := by
    obtain ⟨C, hC, hv⟩ := hvol m
    exact ae_all_iff.mpr fun j => point_ball hP hC hv (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hall] with v hv
  obtain ⟨m, hm⟩ := exists_nat_gt ‖v‖
  intro p hp
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  filter_upwards [hv m j hm, eventually_ge_atTop 1] with n hn hn'
  exact hn.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (by linarith))
    (by positivity))

end Repeated
