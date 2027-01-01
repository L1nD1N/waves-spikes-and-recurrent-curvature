module
public import Bianchi32.Lorentz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace Bianchi32.Curvature
open Set

/-! The limiting curvature passage on the actual finite input and output
sections. Here h = |tanh y| at the section, w = sin p, z = cos p. The
parameter t below is the paper's integrated curvature multiplier ξ.
No positive lower bound is imposed on |tanh y| between the cuts. -/

def den (h w : ℝ) := 4-4*h*w+h^2
def gain (h w : ℝ) := (4-h^2)/den h w
def out (h w : ℝ) := (4*h-(4+h^2)*w)/den h w
def F (z t : ℝ) := 1-t^2*z^2
def G (h w t : ℝ) := 2-(2-h*w)*t
def mass (h w z t : ℝ) := F z t - G h w t ^ 2

variable {h w z t : ℝ}

theorem den_bounds (hh : h ∈ Icc (0:ℝ) 1) (hw : |w| ≤ 1) :
    1 ≤ den h w ∧ den h w ≤ 9 := by
  obtain ⟨hl,hu⟩ := hh
  obtain ⟨hw1,hw2⟩ := abs_le.mp hw
  unfold den
  constructor
  · nlinarith only [mul_nonneg hl (sub_nonneg.mpr hw2),
      mul_nonneg (sub_nonneg.mpr hu) (show (0:ℝ) ≤ 3-h by linarith)]
  · nlinarith only [mul_nonneg hl (show 0 ≤ 1+w by linarith),
      mul_nonneg (sub_nonneg.mpr hu) (show (0:ℝ) ≤ 5+h by linarith)]

theorem separation (hd : den h w ≠ 0) :
    gain h w - 1 = 2*h*(2*w-h)/den h w ∧
    h-2*out h w = gain h w * (2*w-h) := by
  unfold gain out
  constructor <;> field_simp <;> unfold den <;> ring

theorem circle (hd : den h w ≠ 0) (he : z^2+w^2=1) :
    (gain h w*z)^2 + out h w^2 = 1 := by
  unfold gain out
  field_simp
  unfold den
  linear_combination (4-h^2)^2 * he

theorem coordinates (hd : den h w ≠ 0) (he : z^2+w^2=1) :
    F z (gain h w) = out h w ^ 2 ∧ G h w (gain h w) = h*out h w := by
  constructor
  · unfold F
    linear_combination -(circle hd he)
  · unfold gain out G
    field_simp
    unfold den
    ring

theorem factor (hd : den h w ≠ 0) (he : z^2+w^2=1) (t : ℝ) :
    mass h w z t = (1-h^2)*F z t + den h w*(t-1)*(gain h w-t) := by
  rw [mass, mul_comm (den h w),mul_assoc, mul_sub,
    show den h w * gain h w = 4-h^2 from mul_div_cancel₀ _ hd]
  unfold F G den
  linear_combination -(h^2*t^2)*he

theorem infinite_cut (hw : |w| ≤ 1) :
    gain 1 w * (1+2*(1-2*w)/3) = 1 ∧
      -2*out 1 w = -4 + (4-2*w)*gain 1 w := by
  have hd : den 1 w ≠ 0 := by linarith [(den_bounds ⟨zero_le_one,le_rfl⟩ hw).1]
  unfold gain out
  constructor <;> field_simp <;> unfold den <;> ring

theorem limiting_zero (hw : |w| ≤ 1) : out 1 w = 0 ↔ -2*w = -8/5 := by
  have hd : den 1 w ≠ 0 := by linarith [(den_bounds ⟨zero_le_one,le_rfl⟩ hw).1]
  rw [out,div_eq_zero_iff]
  simp only [hd,or_false]
  constructor <;> intro he <;> linarith

/-- Finite-cut map differentiated in an angular chart. Both component
formulas apply also when the cosine vanishes. -/
theorem angular (hh : h ∈ Icc (0:ℝ) 1) (p : ℝ) :
    HasDerivAt (fun a => gain h (Real.sin a)*Real.cos a)
      (gain h (Real.sin p) * out h (Real.sin p)) p ∧
    HasDerivAt (fun a => out h (Real.sin a))
      (-gain h (Real.sin p)^2 * Real.cos p) p := by
  have hp := Real.abs_sin_le_one p
  have hd : den h (Real.sin p) ≠ 0 := by linarith [(den_bounds hh hp).1]
  have hD : HasDerivAt (fun a => den h (Real.sin a)) (-(4*h*Real.cos p)) p := by
    simpa [den] using ((((Real.hasDerivAt_sin p).const_mul (4*h)).const_sub 4).add_const (h^2))
  have hg : HasDerivAt (fun a => gain h (Real.sin a)) _ p :=
    (hasDerivAt_const p (4-h^2)).div hD hd
  constructor
  · convert! hg.mul (Real.hasDerivAt_cos p) using 1
    unfold out gain
    field_simp
    unfold den
    linear_combination -4*h*(4-h^2)*(Real.sin_sq_add_cos_sq p)
  · convert! ((((Real.hasDerivAt_sin p).const_mul (4+h^2)).const_sub (4*h)).div hD hd) using 1
    unfold gain
    field_simp
    unfold den
    ring

structure Incoming (h w z : ℝ) : Prop where
  positive : 0 < h
  finite : h < 1
  unit : z^2 + w^2 = 1
  entering : h < 2*w
  regular : out h w ≠ 0

variable (a : Incoming h w z)
include a

theorem den_pos : 0 < den h w := by
  have hw : |w| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [a.unit,sq_nonneg z]
  exact zero_lt_one.trans_le (den_bounds ⟨a.positive.le,a.finite.le⟩ hw).1

theorem gain_gt : 1 < gain h w := by
  apply sub_pos.mp
  rw [(separation (den_pos a).ne').1]
  exact div_pos (mul_pos (by have := a.positive; positivity) (sub_pos.mpr a.entering)) (den_pos a)

theorem transverse : 2*h*(h-2*w) < 0 ∧ 0 < 2*h*(h-2*out h w) := by
  rw [(separation (den_pos a).ne').2]
  have hh := a.positive
  have hr := zero_lt_one.trans (gain_gt a)
  exact ⟨mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr a.entering),
    mul_pos (by positivity) (mul_pos hr (sub_pos.mpr a.entering))⟩

theorem lower (ht : t ∈ Icc 1 (gain h w)) :
    out h w^2 ≤ F z t ∧ (1-h^2)*F z t ≤ mass h w z t := by
  obtain ⟨ht1,ht2⟩ := ht
  have hd := den_pos a
  constructor
  · rw [←(coordinates hd.ne' a.unit).1]
    unfold F
    apply sub_le_sub_left
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith) ht2 2) (sq_nonneg z)
  · rw [factor hd.ne' a.unit]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hd.le (sub_nonneg.mpr ht1))
      (sub_nonneg.mpr ht2))

theorem positive (ht : t ∈ Icc 1 (gain h w)) :
    0 < F z t ∧ 0 < mass h w z t := by
  obtain ⟨hf,hn⟩ := lower a ht
  have hp := lt_of_lt_of_le (sq_pos_of_ne_zero a.regular) hf
  exact ⟨hp,lt_of_lt_of_le (mul_pos (by nlinarith only [a.positive,a.finite]) hp) hn⟩

theorem first_return (ht : t ∈ Ioo 1 (gain h w)) :
    1-h^2 < mass h w z t / F z t := by
  rw [lt_div_iff₀ (positive a ⟨ht.1.le,ht.2.le⟩).1,factor (den_pos a).ne' a.unit]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (den_pos a) (sub_pos.mpr ht.1))
    (sub_pos.mpr ht.2))

theorem endpoints : mass h w z 1 / F z 1 = 1-h^2 ∧
    mass h w z (gain h w) / F z (gain h w) = 1-h^2 := by
  have hl := (positive a (left_mem_Icc.mpr (gain_gt a).le)).1
  have hr := (positive a (right_mem_Icc.mpr (gain_gt a).le)).1
  constructor
  · rw [div_eq_iff hl.ne',factor (den_pos a).ne' a.unit]
    ring
  · rw [div_eq_iff hr.ne',factor (den_pos a).ne' a.unit]
    ring

end Bianchi32.Curvature
