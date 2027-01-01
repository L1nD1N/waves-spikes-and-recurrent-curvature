module
public import Transition.Background

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

/-! Run the first-exit estimate in both directions from the centre.
The reversed curve solves the equation for −v, with exactly the same
Lipschitz constant. No differentiability at the outer endpoints is used. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem reverse_deriv {x : ℝ → E} {p : E} {t : ℝ} (hx : HasDerivAt x p (-t)) :
    HasDerivAt (x ∘ Neg.neg) (-p) t := by
  simpa using! hx.scomp t (hasDerivAt_neg t)

theorem centered_tube {v : E → E} {x y : ℝ → E} {s : Set E} {K : ℝ≥0} {b ε r : ℝ}
    (hv : LipschitzOnWith K v s)
    (hx : ContinuousOn x (Icc (-b) b))
    (dx : ∀ t ∈ Ioo (-b) b, dist (x t) (y t) < r → HasDerivAt x (v (x t)) t)
    (hy : ContinuousOn y (Icc (-b) b))
    (dy : ∀ t ∈ Ioo (-b) b, HasDerivAt y (v (y t)) t)
    (hs : ∀ t ∈ Ioo (-b) b, ball (y t) r ⊆ s)
    (hi : dist (x 0) (y 0) ≤ ε) (hsmall : ε * exp (K * b) < r)
    (t : ℝ) (ht : t ∈ Icc (-b) b) :
    dist (x t) (y t) ≤ ε * exp (K * |t|) := by
  have hc : Icc 0 b ⊆ Icc (-b) b :=
    fun u hu => ⟨by linarith [hu.1,hu.2],hu.2⟩
  have ho : Ico 0 b ⊆ Ioo (-b) b :=
    fun u hu => ⟨by linarith [hu.1,hu.2],hu.2⟩
  have hsmall' : ε * exp (K * (b-0)) < r := by simpa
  rcases le_total 0 t with hp|hn
  · have h := tube hv (hx.mono hc)
      (fun u hu h => (dx u (ho hu) h).hasDerivWithinAt)
      (hy.mono hc) (fun u hu => (dy u (ho hu)).hasDerivWithinAt)
      (fun u hu => hs u (ho hu)) hi hsmall' t ⟨hp, ht.2⟩
    simpa only [abs_of_nonneg hp,sub_zero] using h

  · have hc' : MapsTo Neg.neg (Icc 0 b) (Icc (-b) b) :=
      fun u hu => ⟨neg_le_neg hu.2,by change -u ≤ b; linarith [hu.1,hu.2]⟩
    have ho' : MapsTo Neg.neg (Ico 0 b) (Ioo (-b) b) :=
      fun u hu => ⟨neg_lt_neg hu.2,by change -u < b; linarith [hu.1,hu.2]⟩
    have hv' : LipschitzOnWith K (Neg.neg ∘ v) s := by
      rw [← one_mul K]
      exact LipschitzWith.id.neg.comp_lipschitzOnWith hv
    have hi' : dist ((x ∘ Neg.neg) 0) ((y ∘ Neg.neg) 0) ≤ ε := by simpa
    have h := tube hv' (hx.comp continuousOn_neg hc')
      (fun u hu h => (reverse_deriv (dx (-u) (ho' hu) h)).hasDerivWithinAt)
      (hy.comp continuousOn_neg hc')
      (fun u hu => (reverse_deriv (dy (-u) (ho' hu))).hasDerivWithinAt)
      (fun u hu => hs (-u) (ho' hu)) hi' hsmall' (-t)
        ⟨neg_nonneg.mpr hn,by linarith [ht.1]⟩
    simpa only [abs_of_nonpos hn,sub_zero,Function.comp_apply,neg_neg] using h

end Transition.Background
