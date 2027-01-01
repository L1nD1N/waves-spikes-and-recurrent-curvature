module
public import Transition.Background
public import Transition.TiltPhase
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Matching the radius by R(0) = 1. The tilt here is the real
quantity Base.e = h c. The exponential loss in the relative error
comes from integrating a small speed error towards a small radius. -/

def window (L : ℝ) := Icc (-(L+2)) (L+2)
def loss (L ε : ℝ) := 2*ε*exp (L+2)
def time (R : ℝ → ℝ) (u : ℝ) := -log (R u)

structure Data (L ε : ℝ) (A : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop where
  length : 0 ≤ L
  small : loss L ε ≤ 1/4
  speed : ∀ u ∈ window L, |(A u).c * exp u - 1| ≤ ε
  tilt : ∀ u ∈ window L, |(A u).e| ≤ ε
  cont : ContinuousOn R (window L)
  initial : R 0 = 1
  radius : ∀ u ∈ Ioo (-(L+2)) (L+2),
    HasDerivAt R (-(A u).c / (1-(A u).e^2)) u

variable {L ε u : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

namespace Data

theorem zero_mem (h : Data L ε A R) : 0 ∈ window L := by
  constructor <;> linarith [h.length]

theorem nonneg (h : Data L ε A R) : 0 ≤ ε :=
  (abs_nonneg _).trans (h.tilt 0 h.zero_mem)

theorem loss_ge (h : Data L ε A R) : 2*ε ≤ loss L ε :=
  le_mul_of_one_le_right (mul_nonneg (by norm_num) h.nonneg)
    (one_le_exp (by linarith [h.length]))

theorem small_error (h : Data L ε A R) : ε ≤ 1/8 := by
  linarith [h.loss_ge,h.small]

theorem regular (h : Data L ε A R) (hu : u ∈ window L) : 3/4 ≤ 1-(A u).e^2 :=
  Background.tilt_margin ((h.tilt u hu).trans (by linarith [h.small_error]))

theorem speed_bound (h : Data L ε A R) (hu : u ∈ window L) :
    |(A u).c * exp u / (1-(A u).e^2) - 1| ≤ 2*ε := by
  have hp : 0 < 1-(A u).e^2 := by linarith [h.regular hu]
  rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have he2 : (A u).e^2 ≤ ε/2 := by
    nlinarith [sq_abs (A u).e,h.tilt u hu,h.small_error,abs_nonneg (A u).e]
  obtain ⟨hl,hr⟩ := abs_le.mp (h.speed u hu)
  rw [abs_le]
  constructor <;> nlinarith [h.regular hu,h.nonneg,sq_nonneg (A u).e]

theorem radius_deriv_bound (h : Data L ε A R) (hu : u ∈ window L) :
    -(1+2*ε)*exp (-u) ≤ -(A u).c / (1-(A u).e^2) ∧
    -(A u).c / (1-(A u).e^2) ≤ -(1-2*ε)*exp (-u) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (h.speed_bound hu)
  rw [← div_mul_eq_mul_div] at hl hr
  rw [exp_neg,← div_eq_mul_inv,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    le_div_iff₀ (exp_pos _),neg_div]
  constructor <;> linarith

private theorem cmp_deriv (h : Data L ε A R) (c : ℝ)
    (hu : u ∈ Ioo (-(L+2)) (L+2)) :
    HasDerivAt (fun s => R s - c*exp (-s))
      (-(A u).c / (1-(A u).e^2) + c*exp (-u)) u := by
  convert! (h.radius u hu).sub ((hasDerivAt_id' u).neg.exp.const_mul c) using 1
  simp only [Pi.neg_apply]
  ring

theorem upper_mono (h : Data L ε A R) :
    MonotoneOn (fun s => R s - (1+2*ε)*exp (-s)) (window L) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc ..) (h.cont.sub (by fun_prop))
  · rw [interior_Icc]
    exact fun s hs => (h.cmp_deriv _ hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    erw [(h.cmp_deriv (1+2*ε) hs).deriv]
    linarith [(h.radius_deriv_bound (Ioo_subset_Icc_self hs)).1]

theorem lower_anti (h : Data L ε A R) :
    AntitoneOn (fun s => R s - (1-2*ε)*exp (-s)) (window L) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (h.cont.sub (by fun_prop))
  · rw [interior_Icc]
    exact fun s hs => (h.cmp_deriv _ hs).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    erw [(h.cmp_deriv (1-2*ε) hs).deriv]
    linarith [(h.radius_deriv_bound (Ioo_subset_Icc_self hs)).2]

theorem radius_bound (h : Data L ε A R) (hu : u ∈ window L) :
    |R u * exp u - 1| ≤ loss L ε := by
  have E := exp_pos u
  have hl : 2*ε * exp u ≤ loss L ε :=
    mul_le_mul_of_nonneg_left (exp_le_exp.mpr hu.2) (mul_nonneg (by norm_num) h.nonneg)
  have he := h.nonneg
  apply abs_le.mpr
  rcases le_total 0 u with hpos|hneg
  · have hb := mul_le_mul_of_nonneg_right (h.upper_mono h.zero_mem hu hpos) E.le
    have hc := mul_le_mul_of_nonneg_right (h.lower_anti h.zero_mem hu hpos) E.le
    simp only [h.initial,neg_zero,exp_zero,exp_neg,mul_one,sub_mul,mul_assoc,
      inv_mul_cancel₀ E.ne'] at hb hc
    constructor <;> linarith
  · have hb := mul_le_mul_of_nonneg_right (h.upper_mono hu h.zero_mem hneg) E.le
    have hc := mul_le_mul_of_nonneg_right (h.lower_anti hu h.zero_mem hneg) E.le
    simp only [h.initial,neg_zero,exp_zero,exp_neg,mul_one,sub_mul,mul_assoc,
      inv_mul_cancel₀ E.ne'] at hb hc
    constructor <;> nlinarith [h.loss_ge]

theorem radius_pos (h : Data L ε A R) (hu : u ∈ window L) : 0 < R u := by
  have hh : 0 < R u * exp u := by linarith [(abs_le.mp (h.radius_bound hu)).1,h.small]
  exact pos_of_mul_pos_left hh (exp_pos u).le

end Data
end Transition.Clock
