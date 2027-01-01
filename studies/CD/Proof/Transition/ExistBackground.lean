module
public import Transition.ExistBackgroundRadius

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Existence from central data. The prescribed h is retained, and
both the homogeneous solution and the matched radius are constructed.
The sole smallness requirement is the one in `of_center_sharp`. -/

variable {M m L ε : ℝ}

private theorem normalized_small (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hsmall : (8+4*M^2) * ε * exp (((Background.K M : ℝ)+1)*(L+2)) ≤ 1/2) :
    ε * exp (Background.K M * (L+2)) < 1/2 := by
  let D := ε * exp (Background.K M * (L+2))
  have hd : 0 ≤ D := by unfold D; positivity
  have ha : 8 * D ≤ (8+4*M^2) * D := by gcongr; nlinarith
  have hb : (8+4*M^2) * D ≤ (8+4*M^2) * D * exp (L+2) :=
    le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith))
  rw [add_mul (Background.K M : ℝ) 1,one_mul,exp_add (Background.K M * (L+2)),
    ← mul_assoc, mul_assoc (8+4*M^2) ε] at hsmall
  change D < 1/2
  linarith

/-- Any central real data satisfying the explicit perturbative estimate
produce a background and a matched clock over the full comparison window.
No solution, continuity, regularity or interval estimate is assumed. -/
theorem exists_of_center_sharp (A₀ : Base ℝ) (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hU : ‖A₀.U - Background.taub m 0‖ ≤ ε) (he : |A₀.e| ≤ ε)
    (hN : |A₀.N| ≤ ε) (hc : |A₀.c - 1| ≤ ε)
    (hsmall : (8+4*M^2) * ε * exp (((Background.K M : ℝ)+1)*(L+2)) ≤ 1/2) :
    ∃ (A : ℝ → Base ℝ) (R : ℝ → ℝ), A 0 = A₀ ∧ (∀ u, (A u).h = A₀.h) ∧
      Evolution L A ∧ ContinuousOn R (window L) ∧ R 0 = 1 ∧
      (∀ u ∈ source L, |(A u).e| < 1 → HasDerivAt R (-(A u).c / (1-(A u).e^2)) u) ∧
      Close M m L (ε * exp (Background.K M * (L+2))) A R ∧
      error M L (ε * exp (Background.K M * (L+2))) ≤ 1/2 := by
  have hi : dist (A₀.U,A₀.e,A₀.N,A₀.c) (Background.model m 1 0) ≤ ε := by
    rw [Background.model,Background.dist_reference,max_le_iff,max_le_iff,max_le_iff]
    exact ⟨hU,he,hN,hc⟩

  obtain ⟨x,hx,hxc,hxd,hxt⟩ := Background.exists_centered hm (show 0 ≤ L+2 by linarith)
    hi (normalized_small hL ((abs_nonneg _).trans he) hsmall)
  obtain ⟨A,hA,hconst,hs,hreg⟩ := recover_background hL A₀ hx hxc hxd hxt
  obtain ⟨R,hR,h₀,hr⟩ := radius_primitive hL hs (fun t ht => (hreg t ht).2)
  have dR (u : ℝ) (hu : u ∈ source L) (_ : |(A u).e| < 1) :=
    hr u (Ioo_subset_Icc_self hu)
  refine ⟨A,R,hA,hconst,hs,hR.continuousOn,h₀,dR,?_⟩
  apply of_center_sharp hm hL hs hR.continuousOn h₀ dR _ _ _ _ hsmall
  · rwa [hA]
  · rwa [hA]
  · rwa [hA]
  · rwa [hA]

/-- The constant h is exactly the ratio of the two central data e and c.
In particular there is no possibility of a zero-speed exception at u = 0. -/
theorem Close.fixed_tilt {A : ℝ → Base ℝ} {R : ℝ → ℝ} {A₀ : Base ℝ}
    (h : Close M m L ε A R) (hi : A 0 = A₀) (hc : ∀ t, (A t).h = A₀.h) :
    0 < A₀.c ∧ ∀ t, (A t).h = A₀.e / A₀.c := by
  have hp := h.c_pos h.zero_mem
  rw [hi] at hp
  exact ⟨hp,fun t => (hc t).trans ((div_eq_iff hp.ne').mpr rfl).symm⟩

end Transition.Clock
