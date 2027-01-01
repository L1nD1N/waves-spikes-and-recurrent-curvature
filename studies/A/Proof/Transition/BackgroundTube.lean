module
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

/-! Grönwall comparison without a prior trapping assumption.
Only the trajectory in the tube needs to satisfy the equation. If the
tube were left, comparison up to the first exit would contradict the
assumed smallness of the propagated initial error. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tube {v : E → E} {x y : ℝ → E} {s : Set E} {K : ℝ≥0} {a b ε r : ℝ}
    (hv : LipschitzOnWith K v s)
    (hx : ContinuousOn x (Icc a b))
    (dx : ∀ t ∈ Ico a b, dist (x t) (y t) < r → HasDerivWithinAt x (v (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b))
    (dy : ∀ t ∈ Ico a b, HasDerivWithinAt y (v (y t)) (Ici t) t)
    (hs : ∀ t ∈ Ico a b, ball (y t) r ⊆ s)
    (hi : dist (x a) (y a) ≤ ε) (hsmall : ε * exp (K * (b-a)) < r) :
    ∀ t ∈ Icc a b, dist (x t) (y t) ≤ ε * exp (K * (t-a)) := by
  have he := dist_nonneg.trans hi
  have hr : 0 < r := lt_of_le_of_lt (by positivity) hsmall
  have prefix_bound (u : ℝ) (hu : u ∈ Icc a b)
      (hp : ∀ t ∈ Ico a u, dist (x t) (y t) < r) :
      ∀ t ∈ Icc a u, dist (x t) (y t) ≤ ε * exp (K * (t-a)) := by
    have hc : Icc a u ⊆ Icc a b := Icc_subset_Icc_right hu.2
    have ho : Ico a u ⊆ Ico a b := Ico_subset_Ico_right hu.2
    exact dist_le_of_trajectories_ODE_of_mem (v := fun _ => v) (s := fun _ => s)
      (fun _ _ => hv) (hx.mono hc) (fun t ht => dx t (ho ht) (hp t ht))
      (fun t ht => hs t (ho ht) (hp t ht)) (hy.mono hc) (fun t ht => dy t (ho ht))
      (fun t ht => hs t (ho ht) (mem_ball_self hr)) hi

  intro t ht
  have hab := ht.1.trans ht.2
  apply prefix_bound b (right_mem_Icc.mpr hab) _ t ht
  intro u hu
  by_contra! h
  let exits := {u ∈ Icc a b | r ≤ dist (x u) (y u)}
  have hclosed : IsClosed exits := isClosed_Icc.isClosed_le continuousOn_const (fun t ht =>
    Filter.Tendsto.dist (hx t ht) (hy t ht))
  have hc : IsCompact exits := isCompact_Icc.of_isClosed_subset hclosed fun _ hp => hp.1
  obtain ⟨w,⟨hw,hbad⟩,hfirst⟩ := hc.exists_isLeast ⟨u,Ico_subset_Icc_self hu,h⟩
  have hin (p : ℝ) (hp : p ∈ Ico a w) : dist (x p) (y p) < r := by
    by_contra! h₁
    exact hp.2.not_ge (hfirst ⟨⟨hp.1,hp.2.le.trans hw.2⟩,h₁⟩)
  have hlim := hbad.trans (prefix_bound w hw hin w (right_mem_Icc.mpr hw.1))
  apply hsmall.not_ge
  refine hlim.trans ?_
  gcongr
  exact hw.2

end Transition.Background
