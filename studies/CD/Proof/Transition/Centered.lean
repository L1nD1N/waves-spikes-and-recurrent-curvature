module
public import Transition.CenteredBackground

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Matching from central data. The sole perturbative condition in
`of_center` or `of_center_sharp` is the explicit bound involving the
initial error, the mass bound and the half-length of the window. -/

variable {M m L ε D : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

private theorem of_center_aux (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : Evolution L A)
    (hR : ContinuousOn R (window L)) (h₀ : R 0 = 1)
    (dR : ∀ u ∈ source L, |(A u).e| < 1 → HasDerivAt R (-(A u).c / (1-(A u).e^2)) u)
    (hU : ‖(A 0).U - Background.taub m 0‖ ≤ ε) (he : |(A 0).e| ≤ ε)
    (hN : |(A 0).N| ≤ ε) (hc : |(A 0).c - 1| ≤ ε)
    (hD : ε * exp (Background.K M * (L+2)) ≤ D) (hsmall : error M L D ≤ 1/2) :
    Close M m L D A R ∧ error M L D ≤ 1/2 := by
  have he₀ := (abs_nonneg _).trans he
  have hd : 0 ≤ D := (mul_nonneg he₀ (exp_pos _).le).trans hD
  have hd₁ : 2*D ≤ loss L D :=
    le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith))
  have hd₂ : 4*loss L D ≤ error M L D :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by unfold loss; positivity)
  have hD' : D < 1/2 := by linarith
  have hb (u : ℝ) (hu : u ∈ window L) :
      ‖(A u).U - Background.taub m u‖ ≤ D ∧ |(A u).e| ≤ D ∧
        |(A u).N| ≤ D ∧ |(A u).c * exp u - 1| ≤ D := by
    have hh := center_bound hm hs hU he hN hc (hD.trans_lt hD') u hu
    have hd' : dist (normalized A u) (Background.model m 1 u) ≤ D := by
      refine hh.trans (le_trans ?_ hD)
      have hu' := abs_le.mpr (show -(L+2) ≤ u ∧ u ≤ L+2 from hu)
      gcongr
    rwa [Background.model,Background.dist_reference,max_le_iff,max_le_iff,max_le_iff] at hd'
  refine ⟨⟨⟨hL,by linarith,fun u hu => (hb u hu).2.2.2,fun u hu => (hb u hu).2.1,hR,h₀,?_⟩,
    hm,fun u hu => (hb u hu).1,fun u hu => (hb u hu).2.2.1⟩,hsmall⟩
  intro u hu
  exact dR u hu ((hb u (Ioo_subset_Icc_self hu)).2.1.trans_lt (by linarith))

/-- The same error interface as `of_initial`, now from u = 0. -/
theorem of_center (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : Evolution L A)
    (hR : ContinuousOn R (window L)) (h₀ : R 0 = 1)
    (dR : ∀ u ∈ source L, |(A u).e| < 1 → HasDerivAt R (-(A u).c / (1-(A u).e^2)) u)
    (hU : ‖(A 0).U - Background.taub m 0‖ ≤ ε) (he : |(A 0).e| ≤ ε)
    (hN : |(A 0).N| ≤ ε) (hc : |(A 0).c - 1| ≤ ε)
    (hsmall : (8+4*M^2) * ε * exp ((Background.rate M+1)*(L+2)) ≤ 1/2) :
    Close M m L (Background.error M ε (L+2)) A R ∧
      error M L (Background.error M ε (L+2)) ≤ 1/2 := by
  rw [← error_eq] at hsmall
  refine of_center_aux hm hL hs hR h₀ dR hU he hN hc ?_ hsmall
  have he₀ := (abs_nonneg _).trans he
  have hK : (Background.K M : ℝ) ≤ Background.rate M := by
    unfold Background.rate
    linarith [(Background.K M).coe_nonneg]
  unfold Background.error
  gcongr

/-- Each direction travels for at most L+2. The sharper exponential rate
uses only one copy of the Lipschitz bound in addition to the radius loss. -/
theorem of_center_sharp (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : Evolution L A)
    (hR : ContinuousOn R (window L)) (h₀ : R 0 = 1)
    (dR : ∀ u ∈ source L, |(A u).e| < 1 → HasDerivAt R (-(A u).c / (1-(A u).e^2)) u)
    (hU : ‖(A 0).U - Background.taub m 0‖ ≤ ε) (he : |(A 0).e| ≤ ε)
    (hN : |(A 0).N| ≤ ε) (hc : |(A 0).c - 1| ≤ ε)
    (hsmall : (8+4*M^2) * ε * exp (((Background.K M : ℝ)+1)*(L+2)) ≤ 1/2) :
    Close M m L (ε * exp (Background.K M * (L+2))) A R ∧
      error M L (ε * exp (Background.K M * (L+2))) ≤ 1/2 := by
  refine of_center_aux hm hL hs hR h₀ dR hU he hN hc le_rfl ?_
  rw [error,loss]
  rw [add_mul (Background.K M : ℝ) 1,one_mul,exp_add (Background.K M * (L+2))] at hsmall
  linarith

end Transition.Clock
