module
public import Bianchi32.OccBoxes
public import Bianchi32.Growth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory
open scoped ENNReal Real

/-! Quantitative angular concentration when support is small. This
uses only the polar chart, the constraint sphere and the principal
argument convention. All bounds hold also at a vanishing polar radius. -/

variable {q : State} {R T : ℝ}

private theorem abs_sin_angle (q : State) :
    Real.sin |LogVol.angle q| = |Real.sin (LogVol.angle q)| := by
  have hh := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (angle_bound q)
  rcases le_total 0 (LogVol.angle q) with h|h
  · rw [abs_of_nonneg h] at hh ⊢
    exact (abs_of_nonneg hh).symm
  · rw [abs_of_nonpos h,Real.sin_neg] at hh ⊢
    exact (abs_of_nonpos (neg_nonneg.mp hh)).symm

theorem angular_deficit (h : Sector q) :
    2 / π^2 * (|LogVol.angle q| - π/6)^2 ≤ 2 - q 1 := by
  let z := Complex.mk (zz q / √3) (ss q)
  have hz : ‖z‖ ≤ 1 := by
    have hh := sphere h.1 h.2.1
    have hu : ‖z‖^2 = (zz q)^2/3 + (ss q)^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp only [z,←sq,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    nlinarith only [hu,hh,Bsq_pos h.2.1,sq_nonneg (q 2),norm_nonneg z]
  have hx : q 1 ≤ zz q + |ss q| := by
    have hc : |hh q| ≤ 1 := abs_le_of_sq_le_sq (by
      have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos h.2.1).le
      linarith [hsq h.2.1]) zero_le_one
    have he : ss q * hh q ≤ |ss q| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hc
    unfold zz
    linarith [mixed h.1 h.2.1]
  let θ := |LogVol.angle q| - π/6
  have ht : |θ| ≤ π := by
    unfold θ
    exact abs_le.mpr ⟨by linarith [abs_nonneg (LogVol.angle q),Real.pi_pos],
      by linarith [angle_bound q,Real.pi_pos]⟩
  have hcos : ‖z‖*Real.cos (LogVol.angle q) = zz q / √3 := Complex.norm_mul_cos_arg z
  have hsin : ‖z‖*|Real.sin (LogVol.angle q)| = |ss q| := by
    have hu : ‖z‖*Real.sin (LogVol.angle q) = ss q := Complex.norm_mul_sin_arg z
    rw [←hu,abs_mul,abs_of_nonneg (norm_nonneg z)]
  have he : zz q + |ss q| = 2 * ‖z‖ * Real.cos θ := by
    rw [show θ = |LogVol.angle q|-π/6 from rfl,Real.cos_sub,Real.cos_abs,abs_sin_angle,
      Real.sin_pi_div_six,Real.cos_pi_div_six]
    have hcos' := (eq_div_iff (show √3 ≠ 0 by positivity)).mp hcos
    linear_combination -hcos' - hsin
  have hθ : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hw : 2*‖z‖*Real.cos θ ≤ 1+Real.cos θ := by
    have h₁ := mul_nonneg (sub_nonneg.mpr hz)
      (show 0 ≤ 1 + Real.cos θ by linarith [(abs_le.mp hθ).1])
    have h₂ := mul_nonneg (norm_nonneg z) (sub_nonneg.mpr (abs_le.mp hθ).2)
    linarith
  change 2 / π^2 * θ^2 ≤ 2 - q 1
  linarith only [Real.cos_le_one_sub_mul_cos_sq ht,hw,hx,he]

/-- Comparison of the support with each of the potentially small
coordinates, retaining the angular correction. -/
theorem cusp_components (h : Sector q) :
    ll q ≤ 3 * I q ∧ (2-q 1) * mm q ≤ 6 * I q := by
  have hm := (walls_nonneg h.1 h.2.2 h.2.1).1
  have hl := Growth.ll_nonneg h.1 h.2.2 h.2.1
  have hz : 0 ≤ 2 - q 1 := by linarith [(abs_le.mp (BianchiPast.coord q h.1 1)).2]
  have hh := support_lower h.1 h.2.2 h.2.1
  constructor <;> linarith [mul_nonneg hz hm]

/-- The angular estimate holds for every R. When m is small, the
condition on the clock gives a constant lower bound for R/T. -/
theorem cusp_concentration (h : Sector q) (hT : 0 < T) (hR : 1 ≤ R)
    (ht : T/2 ≤ total q) (hs : 1+I q ≤ R) :
    uu q ≤ 3*R ∧ |yy q| ≤ 4*R ∧
    abs (|LogVol.angle q| - π/6) ≤ 8*π*√(R/T) := by
  obtain ⟨hl,hz⟩ := cusp_components h
  obtain ⟨_,hu,hv⟩ := walls_nonneg h.1 h.2.2 h.2.1
  have hy := y_abs h.2.1
  unfold vv at hv hy
  have h₂ : 2 - q 1 ≤ 96*(R/T) := by
    rw [←mul_div_assoc,le_div_iff₀ hT]
    obtain ⟨hzl,hzu⟩ := abs_le.mp (BianchiPast.coord q h.1 1)
    rcases le_total (T/4) (mm q) with he|he
    · linarith [mul_le_mul_of_nonneg_left he (show 0 ≤ 2-q 1 by linarith)]
    · unfold total at ht
      linarith [mul_le_mul_of_nonneg_right hzl hT.le]
  have hh := (angular_deficit h).trans h₂
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hh
  refine ⟨by linarith,by linarith,abs_le_of_sq_le_sq ?_ (by positivity)⟩
  rw [mul_pow,Real.sq_sqrt (show 0 ≤ R/T by positivity)]
  linarith [show 0 ≤ π^2 * (R/T) by positivity]

end Bianchi32.Occ
