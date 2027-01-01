module
public import Transition.ClockRadius

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Elementary bounds for the matched time and its two rate factors.
These statements use no time derivative of the tilt or speed. -/

variable {L ε u : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

private theorem ratio {a b d : ℝ} (hd : d ≤ 1/4) (ha : |a-1| ≤ d) (hb : |b-1| ≤ d) :
    |a/b-1| ≤ 4*d := by
  have hp : 1/2 ≤ b := by linarith [(abs_le.mp hb).1]
  have hpos : 0 < b := by linarith
  have h₀ := (abs_nonneg _).trans ha
  rw [div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos]
  calc
    _ ≤ 2*d := by
      obtain ⟨hl,hr⟩ := abs_le.mp ha
      obtain ⟨hu,hv⟩ := abs_le.mp hb
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ _ := by nlinarith

private theorem log_bound {a d : ℝ} (hd : d ≤ 1/4) (ha : |a-1| ≤ d) : |log a| ≤ 2*d := by
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  have hp : 0 < a := by linarith
  have h₀ := (abs_nonneg _).trans ha
  have hi : a⁻¹ ≤ 1+2*d := by
    rw [← one_div,div_le_iff₀ hp]
    nlinarith
  exact abs_le.mpr ⟨by linarith [one_sub_inv_le_log_of_pos hp],
    by linarith [log_le_sub_one_of_pos hp]⟩

namespace Data

theorem time_bound (h : Data L ε A R) (hu : u ∈ window L) :
    |time R u-u| ≤ 2 * loss L ε := by
  have hb := log_bound h.small (h.radius_bound hu)
  rw [log_mul (h.radius_pos hu).ne' (exp_pos u).ne',log_exp] at hb
  rw [time,← neg_add',abs_neg]
  exact hb

theorem c_pos (h : Data L ε A R) (hu : u ∈ window L) : 0 < (A u).c := by
  have hp : 0 < (A u).c*exp u := by linarith [(abs_le.mp (h.speed u hu)).1,h.small_error]
  exact pos_of_mul_pos_left hp (exp_pos _).le

theorem speed_ratio (h : Data L ε A R) (hu : u ∈ window L) :
    |(A u).c / R u - 1| ≤ 4 * loss L ε := by
  have hε : ε ≤ loss L ε := by linarith [h.loss_ge,h.nonneg]
  have hh := ratio h.small ((h.speed u hu).trans hε) (h.radius_bound hu)
  rwa [mul_div_mul_right _ _ (exp_pos _).ne'] at hh

theorem rate_pos (h : Data L ε A R) (hu : u ∈ window L) :
    0 < (A u).logRate (R u) :=
  div_pos (h.c_pos hu) (mul_pos (by linarith [h.regular hu]) (h.radius_pos hu))

theorem rates (h : Data L ε A R) (hu : u ∈ window L) :
    |(A u).logRate (R u)-1| ≤ 4 * loss L ε ∧
    |((A u).logRate (R u))⁻¹-1| ≤ 4 * loss L ε := by
  have ha := (h.speed_bound hu).trans h.loss_ge
  have hb := h.radius_bound hu
  have he : (A u).logRate (R u) =
      ((A u).c * exp u / (1-(A u).e^2)) / (R u * exp u) := by
    rw [Base.logRate,div_div,← mul_assoc,mul_div_mul_right _ _ (exp_pos _).ne']
  rw [he,inv_div]
  exact ⟨ratio h.small ha hb,ratio h.small hb ha⟩

theorem time_cont (h : Data L ε A R) : ContinuousOn (time R) (window L) :=
  (h.cont.log fun _ hu => (h.radius_pos hu).ne').neg

theorem time_deriv (h : Data L ε A R) (hu : u ∈ Ioo (-(L+2)) (L+2)) :
    HasDerivAt (time R) ((A u).logRate (R u)) u := by
  convert! ((h.radius u hu).log (h.radius_pos (Ioo_subset_Icc_self hu)).ne').neg using 1
  rw [Base.logRate,neg_div,neg_div,neg_neg,div_div]

theorem time_strict (h : Data L ε A R) : StrictMonoOn (time R) (window L) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) h.time_cont
  rw [interior_Icc]
  intro s hs
  rw [(h.time_deriv hs).deriv]
  exact h.rate_pos (Ioo_subset_Icc_self hs)

end Data
end Transition.Clock
