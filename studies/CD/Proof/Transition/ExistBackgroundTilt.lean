module
public import Transition.ExistBackgroundClip

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

open Background

/-! Recover the physical speed c from d = c exp(u). The tilt e and
c have the same scalar growth rate, so e/c is constant and gives
the original parameter h over the entire interval. -/

variable {L s : ℝ} {x : ℝ → Point}

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {f : ℝ → E × F} {v : E × F}

private theorem first (h : HasDerivAt f v s) :
    HasDerivAt (fun t => (f t).1) v.1 s :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt s h

private theorem second (h : HasDerivAt f v s) :
    HasDerivAt (fun t => (f t).2) v.2 s :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt s h
end

private def speed (x : ℝ → Point) (t : ℝ) : ℝ := (x t).2.2.2 * exp (-t)

private theorem speed_deriv (h : HasDerivAt x (field (x s)) s) :
    HasDerivAt (speed x) (((x s).2.2.1 / 2 - 1) * speed x s) s := by
  have hd := second (second (second h))
  convert! hd.mul (hasDerivAt_neg s).exp using 1
  simp only [speed,field]
  ring

private theorem tilt_deriv (h : HasDerivAt x (field (x s)) s) :
    HasDerivAt (fun t => (x t).2.1) (((x s).2.2.1 / 2 - 1) * (x s).2.1) s :=
  first (second h)

private theorem speed_pos {m : ℝ} (h : dist (x s) (model m 1 s) < 1/2) : 0 < speed x s := by
  rw [model,dist_reference,max_lt_iff,max_lt_iff,max_lt_iff] at h
  exact mul_pos (by linarith [(abs_lt.mp h.2.2.2).1]) (exp_pos _)

private theorem speed_cont (hc : ContinuousOn x (window L)) :
    ContinuousOn (speed x) (window L) :=
  hc.snd.snd.snd.mul ((continuous_exp.comp continuous_neg).continuousOn)

private theorem tilt_fixed (hL : 0 ≤ L) (A₀ : Base ℝ)
    (hi : x 0 = (A₀.U,A₀.e,A₀.N,A₀.c)) (hc : ContinuousOn x (window L))
    (hd : ∀ s ∈ source L, HasDerivAt x (field (x s)) s)
    (hp : ∀ s ∈ window L, 0 < speed x s) (s : ℝ) (hs : s ∈ window L) :
    (x s).2.1 = A₀.h * speed x s := by
  let f := fun u => (x u).2.1 / speed x u
  have hc' : ContinuousOn f (window L) :=
    hc.snd.fst.div (speed_cont hc) fun u hu => (hp u hu).ne'
  have hf (u : ℝ) (hu : u ∈ source L) : HasDerivAt f 0 u := by
    have hu' := Ioo_subset_Icc_self hu
    convert! (tilt_deriv (hd u hu)).div (speed_deriv (hd u hu)) (hp u hu').ne' using 1
    ring
  have hm : MonotoneOn f (window L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc'
    · rw [interior_Icc]
      exact fun u hu => (hf u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun u hu => (hf u hu).deriv.ge
  have ha : AntitoneOn f (window L) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hc'
    · rw [interior_Icc]
      exact fun u hu => (hf u hu).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact fun u hu => (hf u hu).deriv.le
  have hz : 0 ∈ window L := by constructor <;> linarith
  have h₀ : f 0 = A₀.h := by
    apply (div_eq_iff (hp 0 hz).ne').mpr
    simp [speed,hi,Base.e]
  have hs₀ : f s = f 0 := by
    rcases le_total s 0 with h|h
    · exact le_antisymm (hm hs hz h) (ha hs hz h)
    · exact le_antisymm (ha hz hs h) (hm hz hs h)
  exact (div_eq_iff (hp s hs).ne').mp (hs₀.trans h₀)

/-- The normalized IVP supplies the original equations with constant h.
The speed is positive and the denominator stays away from zero. -/
theorem recover_background {m : ℝ} (hL : 0 ≤ L) (A₀ : Base ℝ)
    (hi : x 0 = (A₀.U,A₀.e,A₀.N,A₀.c)) (hc : ContinuousOn x (window L))
    (hd : ∀ s ∈ source L, HasDerivAt x (field (x s)) s)
    (hh : ∀ s ∈ window L, dist (x s) (model m 1 s) < 1/2) :
    ∃ A : ℝ → Base ℝ, A 0 = A₀ ∧ (∀ u, (A u).h = A₀.h) ∧ Evolution L A ∧
      ∀ s ∈ window L, 0 < (A s).c ∧ 3/4 ≤ 1 - (A s).e^2 := by
  let A := fun u => (⟨(x u).1,speed x u,A₀.h,(x u).2.2.1⟩ : Base ℝ)
  have hp (s : ℝ) (hs : s ∈ window L) := speed_pos (hh s hs)
  have ht (s : ℝ) (hs : s ∈ window L) : (A s).e = (x s).2.1 :=
    (tilt_fixed hL A₀ hi hc hd hp s hs).symm
  refine ⟨A,?_,fun u => rfl,?_,?_⟩
  · simp [A,hi,speed]
  · refine ⟨hc.fst,continuousOn_const.mul (speed_cont hc),hc.snd.snd.fst,speed_cont hc,
      ?_,?_,?_,?_⟩
    · intro u hu _
      rw [Base.B,ht _ (Ioo_subset_Icc_self hu)]
      exact first (hd u hu)
    · intro u hu _
      convert! (speed_deriv (hd u hu)).const_mul A₀.h using 1
      simp only [A,Base.e,Base.lam]
      ring
    · exact fun u hu _ => first (second (second (hd u hu)))
    · exact fun u hu _ => speed_deriv (hd u hu)
  · intro u hu
    have hu' := hh u hu
    rw [model,dist_reference,max_lt_iff,max_lt_iff] at hu'
    rw [ht u hu]
    exact ⟨hp u hu,tilt_margin hu'.2.1.le⟩

end Transition.Clock
