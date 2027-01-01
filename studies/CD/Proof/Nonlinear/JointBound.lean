module

public import Nonlinear.JointResidual
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Quantitative form of (15). The bound uses time integrals of the
differentiated errors, the initial values, and the terminal defect. No
estimate of an undivided W is used to control W/Λ. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers Filter Set
open scoped Topology

variable {f : Profile} {p : Domain}

/-- Additional regularity for the first spatial derivatives of the
invariants and integration in time. -/
structure Smooth (f : Profile) (p : Domain) : Prop extends Regular f p where
  y : ContDiffAt ℝ 2 (Y f) p
  n : ContDiffAt ℝ 2 (N f) p
  frame : ContDiffAt ℝ 1 (W f) p
  height : ContDiffAt ℝ 1 (Λ f) p

theorem Smooth.i₁ (h : Smooth f p) : ContDiffAt ℝ 2 (I₁ f) p := by
  have hx := h.x
  have hy := h.y
  have hn := h.n
  have hc := h.c
  unfold I₁ P₁ S
  fun_prop (disch := exact (C_pos f p).ne')

theorem Smooth.i₂ (h : Smooth f p) : ContDiffAt ℝ 2 (I₂ f) p := by
  have hx := h.x
  have hy := h.y
  have hn := h.n
  have hc := h.c
  unfold I₂ P₁ S
  fun_prop (disch := exact pow_ne_zero 3 (C_pos f p).ne')

theorem Smooth.smooth_corrected (h : Smooth f p) : ContDiffAt ℝ 1 (corrected f) p := by
  have hp := (rates h.here).pos
  have hm : ContDiffAt ℝ 1 (momentum f) p :=
    h.frame.div ((h.c.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).mul h.height)
      (mul_ne_zero (C_pos f p).ne' hp.ne')
  exact hm.sub (spatial_smooth (n := 1) (h.correction_smooth.of_le (by norm_num)))

private theorem space_at {g : Scalar} (hg : ContDiffAt ℝ 2 g p) :
    SpaceAt g p (spatial g p) := by
  have hs : ContDiffAt ℝ 2 (fun θ => g (p.1,θ)) p.2 :=
    ContDiffAt.comp p.2 (f := fun θ => (p.1,θ)) hg (contDiffAt_const.prodMk contDiffAt_id)
  exact (hs.differentiableAt (by norm_num)).hasDerivAt

theorem Smooth.variation₁ (h : Smooth f p) :
    TimeAt (spatial (I₁ f)) p (spatial (drift₁ f) p) := by
  exact (mixed h.i₁).1.congr_deriv
    (spatial_congr (h.solves.mono fun _ hq => (invariant₁ hq).deriv))

theorem Smooth.variation₂ (h : Smooth f p) :
    TimeAt (spatial (I₂ f)) p (spatial (drift₂ f) p) := by
  exact (mixed h.i₂).1.congr_deriv
    (spatial_congr (h.solves.mono fun _ hq => (invariant₂ hq).deriv))

private theorem ratio_correction (h : Smooth f p) :
    spatial (correction f) p =
      spatial (ratio f) p / slope f p -
        ratio f p * spatial (slope f) p / slope f p ^ 2 := by
  have hr := ratio_space h.here (space_at h.c)
  have he := (hr.div (space_at h.slope_smooth) h.nz).deriv
  change spatial (correction f) p = _ at he
  rw [he]
  have ho := h.nz
  field_simp

theorem correction_bound (h : Smooth f p)
    (hx : 1 ≤ X f p) (hc : C f p ≤ 1) (ho : 1 / 3 ≤ slope f p) :
    |spatial (correction f) p| ≤
      3 * (|spatial (I₂ f) p| + |spatial (I₁ f) p| + |spatial (defect f) p|) +
      9 * I₁ f p * |spatial (slope f) p| := by
  obtain ⟨hr, hi⟩ := ratio_bounds hx hc
  have hpos : 0 < slope f p := by linarith
  have hd := ratio_space_bound hx hc (ratio_space h.here (space_at h.c))
    (space_at h.i₁) (space_at h.i₂)
  rw [ratio_correction h]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos hpos, abs_of_pos (zero_lt_one.trans_le hr),
    abs_of_pos (pow_pos hpos 2)]
  refine add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 3))) ?_
  · rw [div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left ho (abs_nonneg (spatial (ratio f) p))]
  · rw [div_le_iff₀ (pow_pos hpos 2)]
    have hi0 := (zero_le_one.trans hr).trans hi
    have hh : 1 ≤ 9 * slope f p ^ 2 := by nlinarith
    have hb := mul_le_mul_of_nonneg_left hh
      (mul_nonneg hi0 (abs_nonneg (spatial (slope f) p)))
    linarith only [hb, mul_le_mul_of_nonneg_right hi (abs_nonneg (spatial (slope f) p))]

/-- Initial value plus the total variation contributed by a specified drift. -/
def cost (g b : Scalar) (p : Domain) :=
  |g (0,p.2)| + ∫ t in (0 : ℝ)..p.1, |b (t,p.2)|

theorem bound_of_time {g b : Scalar} (ht : 0 ≤ p.1)
    (hs : ∀ t ∈ Icc 0 p.1, ContDiffAt ℝ 1 g (t,p.2))
    (hd : ∀ t ∈ Icc 0 p.1, TimeAt g (t,p.2) (b (t,p.2))) :
    |g p| ≤ cost g b p := by
  let G := fun t => g (t,p.2)
  let B := fun t => b (t,p.2)
  have hder : ∀ t ∈ uIcc 0 p.1, HasDerivAt G (B t) t := by
    rw [uIcc_of_le ht]
    exact hd
  have hg : ContinuousOn (deriv G) (uIcc 0 p.1) := by
    rw [uIcc_of_le ht]
    intro t h
    have hc : ContDiffAt ℝ 1 G t := ContDiffAt.comp t (f := fun s => (s,p.2))
      (hs t h) (contDiffAt_id.prodMk contDiffAt_const)
    exact (hc.derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  have hb : ContinuousOn B (uIcc 0 p.1) :=
    hg.congr fun t h => (hder t h).deriv.symm
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hb.intervalIntegrable
  have hi := intervalIntegral.abs_integral_le_integral_abs (μ := MeasureTheory.volume) (f := B) ht
  rw [he] at hi
  change |G p.1| ≤ |G 0| + ∫ t in (0 : ℝ)..p.1, |B t|
  calc
    _ = |G 0 + (G p.1 - G 0)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right hi _)

/-- An explicit budget independent of any label-dependent pulse times. -/
def budget (f : Profile) (p : Domain) :=
  cost (corrected f) (spatial (residual f)) p +
    3 * (cost (spatial (I₂ f)) (spatial (drift₂ f)) p +
      cost (spatial (I₁ f)) (spatial (drift₁ f)) p + |spatial (defect f) p|) +
    9 * cost (I₁ f) (drift₁ f) p * |spatial (slope f) p|

/-- Equation (15) with its entire right hand side displayed by budget. -/
theorem momentum_bound (ht : 0 ≤ p.1)
    (h : ∀ t ∈ Icc 0 p.1, Smooth f (t,p.2))
    (hx : 1 ≤ X f p) (hc : C f p ≤ 1) (ho : 1 / 3 ≤ slope f p) :
    |momentum f p| ≤ budget f p := by
  have hp : Smooth f p := h _ (right_mem_Icc.mpr ht)
  have hb := bound_of_time (g := corrected f) (b := spatial (residual f)) ht
    (fun t h' => (h t h').smooth_corrected) (fun t h' => cancellation (h t h').toRegular)
  have hi := bound_of_time (g := I₁ f) (b := drift₁ f) ht
    (fun t h' => (h t h').i₁.of_le (by norm_num)) (fun t h' => invariant₁ (h t h').here)
  have h₁ := bound_of_time (g := spatial (I₁ f)) (b := spatial (drift₁ f)) ht
    (fun t h' => spatial_smooth (n := 1) ((h t h').i₁.of_le (by norm_num)))
    (fun t h' => (h t h').variation₁)
  have h₂ := bound_of_time (g := spatial (I₂ f)) (b := spatial (drift₂ f)) ht
    (fun t h' => spatial_smooth (n := 1) ((h t h').i₂.of_le (by norm_num)))
    (fun t h' => (h t h').variation₂)
  have hcorr := correction_bound hp hx hc ho
  have hm := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hi)
    (abs_nonneg (spatial (slope f) p))
  have he : |momentum f p| ≤ |corrected f p| + |spatial (correction f) p| := by
    simpa [corrected] using abs_add_le (corrected f p) (spatial (correction f) p)
  unfold budget
  linarith only [he, hb, hm, h₁, h₂, hcorr]

end Nonlinear.Joint
