module

public import Repeated.Typical
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace Repeated

open Filter MeasureTheory Metric
open scoped ENNReal

/-! A summable loss in volume gives a fourth-power bound without an
exponential sparsity assumption on the matrices. -/

variable {P : ℕ → Mat}

private theorem fourth_root {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.sqrt x) ^ 4 = x := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx.le]

/-- Every eventually positive weight with summable inverse square is admissible. -/
theorem ae_fourth_weight (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖) {w : ℕ → ℝ}
    (hw : ∀ᶠ n in atTop, 0 < w n) (hs : Summable fun n => (w n ^ 2)⁻¹) :
    ∀ᵐ v : Wave ∂volume, ∀ᶠ n in atTop, ‖(P n).det‖ ≤ w n * ‖(P n).mulVec v‖ ^ 4 := by
  let r (n : ℕ) := Real.sqrt (Real.sqrt (‖(P n).det‖ / w n))
  let bad (n : ℕ) := {v : Wave | (0 < ‖(P n).det‖ ∧ 0 < w n) ∧ ‖(P n).mulVec v‖ < r n}
  have hb (n : ℕ) : volume (bad n) ≤
      ENNReal.ofReal ((w n ^ 2)⁻¹) * volume (ball (0 : Wave) 1) := by
    by_cases hn : 0 < ‖(P n).det‖ ∧ 0 < w n
    · have hq := div_pos hn.1 hn.2
      have hr : 0 < r n := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hq)
      have hr4 : r n ^ 4 = ‖(P n).det‖ / w n := fourth_root hq
      have he : (‖(P n).det‖ ^ 2)⁻¹ * r n ^ 8 = (w n ^ 2)⁻¹ := by
        rw [show 8 = 4 * 2 from rfl, pow_mul, hr4]
        have hdet := hn.1.ne'
        field_simp
      simp only [bad, hn, true_and, volume_preimage _ hn.1 hr, he, le_refl]
    · have hz : bad n = ∅ := Set.eq_empty_of_forall_notMem fun _ hv => hn hv.1
      simp [hz]
  have hsum : ∑' n, volume (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top hs.tsum_ofReal_ne_top measure_ball_ne_top
  filter_upwards [ae_eventually_notMem hsum] with v hv
  filter_upwards [hv,hP,hw] with n hn hp hw'
  have hle : r n ≤ ‖(P n).mulVec v‖ := le_of_not_gt fun h => hn ⟨⟨hp, hw'⟩, h⟩
  apply (div_le_iff₀' hw').mp
  exact (fourth_root (div_pos hp hw')).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 4)

/-- The polynomial loss in the norm can be any power strictly above one eighth. -/
theorem ae_fourth_pow (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖) {p : ℝ} (hp : 1 / 8 < p) :
    ∀ᵐ v : Wave ∂volume, ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) ^ (4 * p) * ‖(P n).mulVec v‖ ^ 4 := by
  apply ae_fourth_weight hP (w := fun n => (n : ℝ) ^ (4 * p))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  · simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    exact Real.summable_nat_rpow_inv.mpr (by norm_num; linarith)

/-- A common full-measure set of incident waves works for every such exponent. -/
theorem ae_all_fourth_pow (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖) :
    ∀ᵐ v : Wave ∂volume, ∀ p : ℝ, 1 / 8 < p → ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) ^ (4 * p) * ‖(P n).mulVec v‖ ^ 4 := by
  have hall (j : ℕ) := ae_fourth_pow hP (p := 1 / 8 + 1 / ((j : ℝ) + 1))
    (lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr hall] with v hv
  intro p hp
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
  filter_upwards [hv j, eventually_ge_atTop 1] with n hn hn'
  exact hn.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (by linarith))
    (by positivity))

theorem ae_fourth (hP : ∀ᶠ n in atTop, 0 < ‖(P n).det‖) :
    ∀ᵐ v : Wave ∂volume, ∀ᶠ n in atTop,
      ‖(P n).det‖ ≤ (n : ℝ) * ‖(P n).mulVec v‖ ^ 4 := by
  simpa only [show 4 * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one] using
    ae_fourth_pow hP (p := 1 / 4) (by norm_num)

end Repeated
