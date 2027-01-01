module
public import Nonlinear.TrapBase
public import Bianchi32.GrowthEnergy
public import Bianchi32.FreeField
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set

/-- Both signs of the curvature lift have the same evolution in this ratio. -/
def ratio (q : State) := ss q / hh q

def Band (δ : ℝ) (q : State) : Prop :=
  Ready δ q ∧ -δ ≤ score q ∧ score q ≤ δ

/-- The escape rate has a positive error from the other walls. -/
def speed (q : State) : ℝ :=
  2 * ee q * (ss q ^ 2 + 2 * ratio q) * score q +
    (4 + hh q ^ 2) * Bsq q * (2 * ee q * ratio q + 3)

variable {q : State} {δ : ℝ}

theorem ratio_mul (h : hh q ≠ 0) : ratio q * hh q = ss q :=
  div_mul_cancel₀ _ h

theorem range_ratio (hs : δ ≤ 1 / 5) (hq : Sector q) (h : Band δ q) :
    3 / 4 ≤ ratio q ∧ ratio q ≤ 21 / 20 := by
  have hh2 : hh q ^ 2 ≤ 1 := by linarith [hsq hq.2.1, Growth.e_nonneg hq.2.1]
  have hp : 0 < 4 + hh q ^ 2 := by positivity
  have hf : -δ ≤ (4 + hh q ^ 2) * ratio q - 4 ∧
      (4 + hh q ^ 2) * ratio q - 4 ≤ δ := h.2
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith [hf.1]
  · apply le_of_mul_le_mul_left _ hp
    linarith [hf.2, sq_nonneg (hh q)]

theorem rate_bounds (hs : δ ≤ 1 / 5) (hq : Sector q) (h : Band δ q) :
    -5 ≤ 2 * ee q * (2 - 4 * ratio q) ∧
    2 * ee q * (2 - 4 * ratio q) ≤ -2 * ee q := by
  obtain ⟨hl,hu⟩ := range_ratio hs hq h
  have h₀ := Growth.e_nonneg hq.2.1
  have h₁ := Growth.e_le hq.2.1
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu h₀]
  · linarith [mul_le_mul_of_nonneg_left hl h₀]

theorem dm_bound (hs : δ ≤ 1 / 5) (hq : Sector q) (h : Band δ q) :
    1 ≤ dm q := by
  obtain ⟨hl,hu⟩ := range_ratio hs hq h
  have hA := Bsq_pos hq.2.1
  have he := Growth.e_nonneg hq.2.1
  have hE := Growth.e_le hq.2.1
  have hR : ratio q ^ 2 ≤ (21 / 20 : ℝ)^2 := by nlinarith
  have hH : hh q ^ 2 * ee q ≤ 1 / 4 := by
    rw [show ee q = 1 - hh q ^ 2 by linarith [hsq hq.2.1]]
    nlinarith [sq_nonneg (hh q ^ 2 - 1 / 2)]
  have hs2 : ss q ^ 2 * ee q ≤ (21 / 20 : ℝ)^2 * (1/4) := by
    rw [← ratio_mul h.1.1, mul_pow, mul_assoc]
    exact mul_le_mul hR hH (by positivity) (by positivity)
  have hρ : radial q < 29 / 100 := by
    rw [rho_eq hq.2.1, add_mul]
    linarith [h.1.2.1, sq_nonneg (q 2), mul_le_of_le_one_right hA.le hE]
  have hz := h.1.2.2.1
  unfold zz at hz
  unfold dm
  linarith

theorem du_bound (hs : δ ≤ 1 / 5) (hq : Sector q) (h : Band δ q) :
    1 / 6 ≤ du q := by
  obtain ⟨hl,hu⟩ := range_ratio hs hq h
  have hA := Bsq_pos hq.2.1
  have hZ : zz q + ss q ^ 2 + Bsq q ≤ 7 / 4 := by
    linarith [sphere hq.1 hq.2.1, sq_nonneg (q 2), sq_nonneg (zz q - 3 / 2)]
  have hR₁ : 2 - 3 * ratio q + ratio q ^ 2 ≤ 5 / 16 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have hR₂ : 9 / 8 ≤ 2 * ratio q ^ 2 := by nlinarith
  have ha := mul_le_mul_of_nonneg_right hR₁ (sq_nonneg (hh q))
  have hb := mul_le_mul_of_nonneg_right hR₂ (show 0 ≤ hh q ^ 4 by positivity)
  have hc : -du q ≤ -1/4 + (2 - 3 * ratio q + ratio q ^ 2) * hh q ^ 2 -
      2 * ratio q ^ 2 * hh q ^ 4 + Bsq q := by
    have hm := mixed hq.1 hq.2.1
    rw [← ratio_mul h.1.1] at hm hZ
    unfold du
    rw [rho_eq hq.2.1, ← ratio_mul h.1.1,
      show ee q = 1 - hh q ^ 2 by linarith [hsq hq.2.1]]
    unfold zz at hZ
    linarith only [hm, hZ, mul_nonneg (sq_nonneg (hh q)) hA.le]
  linarith only [hc, ha, hb, h.1.2.1, sq_nonneg (q 2),
    sq_nonneg (hh q ^ 2 - 5 / 36)]

theorem speed_upper (hd : 0 < δ) (hs : δ ≤ 1 / 5)
    (hq : Sector q) (h : Band δ q) (face : score q = δ) :
    0 < speed q := by
  have he := Growth.e_nonneg hq.2.1
  have hA := Bsq_pos hq.2.1
  have hr : 0 < ratio q := by linarith [(range_ratio hs hq h).1]
  rw [speed,face]
  positivity

theorem speed_lower (hd : 0 < δ) (hs : δ ≤ 1 / 5)
    (hq : Sector q) (h : Band δ q) (face : score q = -δ) :
    speed q < 0 := by
  have he := Growth.e_nonneg hq.2.1
  have he' := Growth.e_le hq.2.1
  have hA := Bsq_pos hq.2.1
  obtain ⟨hl,hu⟩ := range_ratio hs hq h
  have h₁ : 3 ≤ 2 * (ss q ^ 2 + 2 * ratio q) := by linarith [sq_nonneg (ss q)]
  have h₂ : (4 + hh q ^ 2) * (2 * ee q * ratio q + 3) ≤ 5 * (51/10) := by
    have hr : 0 ≤ ratio q := by linarith
    apply mul_le_mul _ _ (by positivity) (by norm_num)
    · linarith [hsq hq.2.1]
    · linarith [mul_le_mul_of_nonneg_left hu he]
  rw [speed,face]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hd.le he),
    mul_le_mul_of_nonneg_left h₂ hA.le, h.1.2.2.2, hA]

end Nonlinear.Trap
