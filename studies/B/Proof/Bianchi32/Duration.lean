module
public import Bianchi32.OrbitWall
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
noncomputable section
namespace Bianchi32.Curvature
open Set

/-! A logarithmic, rather than inverse mass, bound on time in a signed
curvature passage. It remains applicable when the incoming direction
depends on the level of the section. -/

variable {h w z t : ℝ} (a : Incoming h w z)
def offset (h w : ℝ) := (1-h^2)*out h w^2
def tilt (h w : ℝ) := h*(2*w-h)
def nearIn (h w t : ℝ) := offset h w + tilt h w*(t-1)
def nearOut (h w t : ℝ) := offset h w + tilt h w*(gain h w-t)
def comparison (h w z t : ℝ) :=
  Real.log (nearIn h w t) - Real.log (nearOut h w t) - 2*tilt h w*elapsed h w z t

include a
theorem offset_pos : 0 < offset h w :=
  mul_pos (by nlinarith only [a.positive,a.finite]) (sq_pos_of_ne_zero a.regular)

theorem tilt_pos : 0 < tilt h w := mul_pos a.positive (sub_pos.mpr a.entering)

theorem envelope (ht : t ∈ Icc 1 (gain h w)) :
    0 < nearIn h w t ∧ 0 < nearOut h w t ∧
    (nearIn h w t ≤ mass h w z t ∨ nearOut h w t ≤ mass h w z t) := by
  have hb := tilt_pos a
  have ha := offset_pos a
  have hd := den_pos a
  have hi := sub_nonneg.mpr ht.1
  have ho := sub_nonneg.mpr ht.2
  have hw : den h w*(gain h w - 1) = 2*tilt h w := by
    rw [(separation hd.ne').1,mul_div_cancel₀ _ hd.ne',tilt]
    ring
  have hl : offset h w ≤ (1-h^2)*F z t :=
    mul_le_mul_of_nonneg_left (lower a ht).1 (by nlinarith only [a.positive,a.finite])
  refine ⟨add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hi),
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le ho),?_⟩
  rw [factor hd.ne' a.unit]
  rcases le_total (t-1) (gain h w - t) with h1|h1
  · have hb' : tilt h w ≤ den h w*(gain h w-t) := by
      nlinarith only [hw,mul_le_mul_of_nonneg_left h1 hd.le]
    left
    exact add_le_add hl (by nlinarith only [mul_le_mul_of_nonneg_right hb' hi])
  · have hb' : tilt h w ≤ den h w*(t-1) := by
      nlinarith only [hw,mul_le_mul_of_nonneg_left h1 hd.le]
    right
    exact add_le_add hl (mul_le_mul_of_nonneg_right hb' ho)

theorem comparison_deriv (ht : t ∈ Icc 1 (gain h w)) :
    ∃ d : ℝ, HasDerivAt (comparison h w z) d t ∧ 0 ≤ d := by
  obtain ⟨hi,ho,hm⟩ := envelope a ht
  have hb := tilt_pos a
  have hn := (positive a ht).2
  have hX : HasDerivAt (nearIn h w) (tilt h w) t := by
    convert! ((((hasDerivAt_id' t).sub_const 1).const_mul (tilt h w)).const_add
        (offset h w)) using 1
    ring
  have hY : HasDerivAt (nearOut h w) (-(tilt h w)) t := by
    convert! ((((hasDerivAt_id' t).const_sub (gain h w)).const_mul (tilt h w)).const_add
        (offset h w)) using 1
    ring
  refine ⟨_,((hX.log hi.ne').sub (hY.log ho.ne')).sub
    ((elapsed_deriv a ht).const_mul (2*tilt h w)),?_⟩
  have htpos := zero_lt_one.trans_le ht.1
  have hhi := div_pos hb hi
  have hho := div_pos hb ho
  have hu : ∀ q : ℝ, 0 < q → q ≤ mass h w z t →
      2 * tilt h w * rate h w z t ≤ tilt h w / q := by
    intro q hq hqn
    unfold rate
    field_simp
    nlinarith only [hqn, mul_le_mul_of_nonneg_right ht.1 hn.le]
  rw [neg_div]
  rcases hm with hs|hs
  · linarith only [hu _ hi hs,hho]
  · linarith only [hu _ ho hs,hhi]

theorem duration_bound :
    tilt h w * elapsed h w z (gain h w) ≤
      Real.log (offset h w+tilt h w*(gain h w-1)) - Real.log (offset h w) := by
  have hd : DifferentiableOn ℝ (comparison h w z) (Icc 1 (gain h w)) :=
    fun _ ht => (comparison_deriv a ht).choose_spec.1.differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 1 (gain h w)) hd.continuousOn
    (hd.mono interior_subset) (fun u hu => by
      obtain ⟨d,hder,hpos⟩ := comparison_deriv a (interior_subset hu)
      rwa [hder.deriv])
  have hj := (gain_gt a).le
  have he := hm (left_mem_Icc.mpr hj) (right_mem_Icc.mpr hj) hj
  simp only [comparison,nearIn,nearOut,sub_self,mul_zero,add_zero,(time_order a).2.2.1] at he
  linarith only [he]

end Bianchi32.Curvature
