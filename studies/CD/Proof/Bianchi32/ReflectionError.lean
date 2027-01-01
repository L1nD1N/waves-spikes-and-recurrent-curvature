module
public import Bianchi32.Curvature

@[expose] public section
noncomputable section
namespace Bianchi32.Curvature
open Set

/-! Uniform finite-cut versus ideal curvature direction, including the
first angular derivative. The computation is in orthonormal coordinates
on the unit circle, so no inverse angular chart occurs. -/

variable {h w : ℝ}

theorem gain_bounds (hh : h ∈ Icc (0:ℝ) 1) (hw : |w| ≤ 1) :
    0 < gain h w ∧ gain h w ≤ 4 := by
  obtain ⟨hl,hu⟩ := hh
  have hd := (den_bounds ⟨hl,hu⟩ hw).1
  have hp := zero_lt_one.trans_le hd
  rw [gain]
  exact ⟨div_pos (by nlinarith only [hl,hu]) hp,
    (div_le_iff₀ hp).mpr (by nlinarith only [hd,sq_nonneg h])⟩

theorem out_bounds (hh : h ∈ Icc (0:ℝ) 1) (hw : |w| ≤ 1) : |out h w| ≤ 1 := by
  have hd := zero_lt_one.trans_le (den_bounds hh hw).1
  have ht : 0 ≤ 1-w^2 := by obtain ⟨a,b⟩ := abs_le.mp hw; nlinarith
  have he := circle hd.ne' (z := Real.sqrt (1-w^2)) (by rw [Real.sq_sqrt ht]; ring)
  exact abs_le.mpr ⟨by nlinarith only [he,sq_nonneg (gain h w*Real.sqrt (1-w^2))],
    by nlinarith only [he,sq_nonneg (gain h w*Real.sqrt (1-w^2))]⟩

theorem den_error (hh : h ∈ Icc (0:ℝ) 1) (hw : |w| ≤ 1) :
    |den 1 w - den h w| ≤ 6*(1-h^2) := by
  obtain ⟨hl,hu⟩ := hh
  obtain ⟨h1,h2⟩ := abs_le.mp hw
  have hm : |1+h-4*w| ≤ 6 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [show den 1 w-den h w = (1-h)*(1+h-4*w) by unfold den; ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hu),
    mul_nonneg hl (sub_nonneg.mpr hu)]

theorem error_pair (hh : h ∈ Icc (0:ℝ) 1) (hw : |w| ≤ 1) :
    |gain h w-gain 1 w| ≤ 19*(1-h^2) ∧ |out h w-out 1 w| ≤ 11*(1-h^2) := by
  obtain ⟨hl,hu⟩ := hh
  have hcut : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hd := (den_bounds ⟨hl,hu⟩ hw).1
  have hd' := (zero_lt_one.trans_le hd).ne'
  have he := (zero_lt_one.trans_le (den_bounds hcut hw).1).ne'
  have hdif := den_error ⟨hl,hu⟩ hw
  have hsmall : 0 ≤ 1-h^2 := by nlinarith only [hl,hu]
  have hdiff : |h-1| ≤ 1-h^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
  have hhg : |gain 1 w| ≤ 3 := by
    rw [abs_of_pos (gain_bounds hcut hw).1, gain, div_le_iff₀
      (zero_lt_one.trans_le (den_bounds hcut hw).1)]
    nlinarith only [(den_bounds hcut hw).1]
  have aux : ∀ a : ℝ, |a| ≤ |den h w * a| := by
    intro b
    rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hd)]
    exact le_mul_of_one_le_left (abs_nonneg _) hd
  constructor
  · apply (aux _).trans
    have bid : den h w*(gain h w-gain 1 w) =
        (1-h^2)+(den 1 w-den h w)*gain 1 w := by
      simp only [gain]
      field_simp
      ring
    rw [bid]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hsmall,abs_mul]
    linarith only [mul_le_mul hdif hhg (abs_nonneg _) (by positivity)]
  · apply (aux _).trans
    have bid : den h w*(out h w-out 1 w) =
        4*(h-1)+(1-h^2)*w+(den 1 w-den h w)*out 1 w := by
      simp only [out]
      field_simp
      ring
    rw [bid]
    refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hsmall,abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    linarith only [hdiff, mul_le_mul hdif (out_bounds hcut hw) (abs_nonneg _) (by positivity),
      mul_le_of_le_one_right hsmall hw]

/-- Pointwise C¹ error at the angle p. No loss at grazing in this
particular estimate. Grazing still affects the time and the passive
coordinates. -/
theorem directional_error (hh : h ∈ Icc (0:ℝ) 1) (p : ℝ) :
    let f := fun l a => gain l (Real.sin a)*Real.cos a
    let g := fun l a => out l (Real.sin a)
    |f h p - f 1 p| ≤ 19*(1-h^2) ∧ |g h p - g 1 p| ≤ 11*(1-h^2) ∧
    |deriv (f h) p-deriv (f 1) p| ≤ 63*(1-h^2) ∧
    |deriv (g h) p-deriv (g 1) p| ≤ 152*(1-h^2) := by
  intro f g
  let z := Real.cos p
  let w := Real.sin p
  have hw : |w| ≤ 1 := Real.abs_sin_le_one p
  have hz : |z| ≤ 1 := Real.abs_cos_le_one p
  have hcut : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hs : 0 ≤ 1-h^2 := by nlinarith only [hh.1,hh.2]
  obtain ⟨h1,h2⟩ := error_pair hh hw
  obtain ⟨hr,hr'⟩ := gain_bounds hh hw
  obtain ⟨hc,hc'⟩ := gain_bounds hcut hw
  have ha := angular hh p
  have hb := angular hcut p
  refine ⟨?_,h2,?_,?_⟩
  · change |gain h w*z-gain 1 w*z| ≤ _
    rw [←sub_mul,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans h1
  · unfold f
    rw [ha.1.deriv,hb.1.deriv]
    change |gain h w*out h w - gain 1 w*out 1 w| ≤ _
    rw [show gain h w*out h w - gain 1 w*out 1 w =
        (gain h w - gain 1 w)*out h w + gain 1 w*(out h w-out 1 w) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos hc]
    linarith only [mul_le_of_le_one_right (abs_nonneg (gain h w-gain 1 w)) (out_bounds hh hw),
      h1,mul_le_mul hc' h2 (abs_nonneg _) (by norm_num)]
  · unfold g
    rw [ha.2.deriv,hb.2.deriv]
    change |(-gain h w^2*z) - (-gain 1 w^2*z)| ≤ _
    rw [show -gain h w^2*z - -gain 1 w^2*z =
         -((gain h w-gain 1 w)*(gain h w+gain 1 w)*z) by ring,abs_neg,abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) hz).trans ?_
    rw [abs_mul,abs_of_pos (add_pos hr hc)]
    have hi := mul_le_mul h1 (show gain h w+gain 1 w ≤ 8 by linarith)
      (add_pos hr hc).le (show 0 ≤ 19*(1-h^2) by positivity)
    linarith only [hi]

theorem inherited_margin (hh : h ∈ Ioo (0:ℝ) 1) (p : ℝ) (hw : 1 < 2*Real.sin p)
    (hu : 11*(1-h^2) < |out 1 (Real.sin p)|) :
    Incoming h (Real.sin p) (Real.cos p) ∧
      (0 < out h (Real.sin p) ↔ 0 < out 1 (Real.sin p)) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (error_pair (Ioo_subset_Icc_self hh) (Real.abs_sin_le_one p)).2
  have he : out h (Real.sin p) ≠ 0 := by
    intro hz
    rcases le_total 0 (out 1 (Real.sin p)) with h0|h0
    · rw [abs_of_nonneg h0] at hu
      linarith
    · rw [abs_of_nonpos h0] at hu
      linarith
  refine ⟨⟨hh.1,hh.2,by linarith [Real.sin_sq_add_cos_sq p],hh.2.trans hw,he⟩,?_⟩
  rcases le_total 0 (out 1 (Real.sin p)) with h0|h0
  · rw [abs_of_nonneg h0] at hu
    constructor <;> intro hy <;> linarith [sq_nonneg h,hh.1,hh.2,
      show 0 ≤ 1-h^2 by nlinarith only [hh.1,hh.2]]
  · rw [abs_of_nonpos h0] at hu
    constructor <;> intro hy <;> linarith

end Bianchi32.Curvature
