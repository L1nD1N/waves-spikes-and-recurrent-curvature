module
public import Transition.Centered
public import Transition.InterfaceExist

@[expose] public section
noncomputable section
namespace Transition.Uniform
open Set Real Tilt

/-! # Six-dimensional transfer from the central return

The background and its area radius are the input. The inverse clock
transports their coefficients to the entire closed observation window.
For each nonzero real frequency we construct both normalized propagators.
The comparison constant is chosen independently of that frequency.
-/

section Continuity

variable {B : ℝ → Base ℝ} {S : Set ℝ} {κ : ℝ}

/-- The recovered tilt parameter h = ε/c is continuous wherever c is
nonzero. No additional regularity assumption on h is needed. -/
theorem parameters_continuous
    (hu : ContinuousOn (fun s => (B s).U) S)
    (hc : ContinuousOn (fun s => (B s).c) S)
    (he : ContinuousOn (fun s => (B s).e) S)
    (hn : ContinuousOn (fun s => (B s).N) S)
    (hc₀ : ∀ s ∈ S, (B s).c ≠ 0) (hk : κ ≠ 0) :
    ContinuousOn (fun s => parameters (B s) (exp (-s)) κ) S := by
  have hh : ContinuousOn (fun s => (B s).h) S := by
    refine (he.div hc hc₀).congr ?_
    intro s hs
    exact (mul_div_cancel_right₀ _ (hc₀ s hs)).symm
  have hU : ContinuousOn (fun s => (B s).toComplex.U) S := by
    rw [continuousOn_pi]
    intro i
    exact Complex.continuous_ofReal.comp_continuousOn (continuousOn_pi.mp hu i)
  have hN : ContinuousOn (fun s => (B s).toComplex.N) S :=
    Complex.continuous_ofReal.comp_continuousOn hn
  have hH : ContinuousOn (fun s => (B s).toComplex.h) S :=
    Complex.continuous_ofReal.comp_continuousOn hh
  have hD : ContinuousOn (fun s => (B s).toComplex.denom (freq κ)) S :=
    continuousOn_const.add (hH.mul ((hN.div_const _).sub continuousOn_const))
  have hσ : ContinuousOn (fun s => sigma (B s) κ) S :=
    hH.div hD (fun s _ => (B s).denom_ne κ hk)
  have hd : ContinuousOn (fun s => clock (B s) (exp (-s))) S := by
    simp only [clock,Base.logRate,inv_div]
    exact ((continuousOn_const.sub (he.pow 2)).mul
      (continuous_exp.comp continuous_id.neg).continuousOn).div hc hc₀
  exact hU.prodMk ((Complex.continuous_ofReal.comp_continuousOn he).prodMk
    (hN.prodMk ((Complex.continuous_ofReal.comp_continuousOn hd).prodMk hσ)))

theorem baseline_continuous {m : ℝ} :
    Continuous (fun t => baseline (taub m t) 0) := by
  have hu : Continuous (taub m) :=
    continuous_iff_continuousAt.mpr fun t => (Background.taub_deriv m t).continuousAt
  refine Continuous.prodMk ?_ continuous_const
  rw [continuous_pi_iff]
  exact fun i => Complex.continuous_ofReal.comp (continuous_pi_iff.mp hu i)

private theorem principal_continuous (κ : ℝ) (S : Set ℝ) :
    ContinuousOn (fun t => (Complex.I * (↑(κ*exp (-t)) : ℂ)) • principal) S :=
  (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul (continuous_exp.comp continuous_id.neg).continuousOn))).smul
      continuousOn_const

theorem model_continuous (m κ : ℝ) (S : Set ℝ) :
    ContinuousOn (model (taub m) (fun s => exp (-s)) κ) S := by
  have hmap : MapsTo (fun t => baseline (taub m t) 0) S (box |m|) := by
    intro t _
    rw [mem_box]
    have hu : ‖(fun i => (taub m t i : ℂ))‖ ≤ |m|+1 := by
      rw [pi_norm_le_iff_of_nonempty]
      intro i
      rw [Complex.norm_real]
      exact ((norm_le_pi_norm _ i).trans (taub_le m t)).trans (le_add_of_nonneg_right zero_le_one)
    refine ⟨hu,?_,?_,?_,?_⟩ <;> norm_num [baseline]
  have h := (smooth_family |m|).continuousOn.comp baseline_continuous.continuousOn hmap
  simp only [Function.comp_def, family_reference] at h
  exact (principal_continuous κ S).add h

end Continuity

variable {A : ℝ → Base ℝ} {R : ℝ → ℝ} {M m L ε κ : ℝ}

theorem matched_continuous (hs : Clock.Evolution L A) (h : Clock.Close M m L ε A R)
    (hδ : Clock.error M L ε ≤ 1/2) (hk : κ ≠ 0) :
    ContinuousOn (full (Clock.matched L A R) (fun s => exp (-s)) κ) (Icc (-L) L) := by
  have hi : ContinuousOn (Clock.inverse L R) (Icc (-L) L) :=
    fun _ ht => (h.inverse_cont ht).continuousWithinAt
  have hi' : MapsTo (Clock.inverse L R) (Icc (-L) L) (Clock.window L) :=
    fun _ ht => Ioo_subset_Icc_self (h.inverse_mem ht)
  let B := Clock.matched L A R
  have hc : ∀ s ∈ Icc (-L) L, (B s).c ≠ 0 := fun _ ht => (h.c_pos (hi' ht)).ne'
  have hp := parameters_continuous (B := B) (hs.contU.comp hi hi') (hs.contc.comp hi hi')
    (hs.conte.comp hi hi') (hs.contN.comp hi hi') hc hk
  have hmap : MapsTo (fun s => parameters (B s) (exp (-s)) κ) (Icc (-L) L) (box M) :=
    fun t ht => ((h.near ht).mem hδ ((taub_le m t).trans h.bound) hk).1
  have hB := (smooth_family M).continuousOn.comp hp hmap
  simp only [Function.comp_def, family_actual] at hB
  exact (principal_continuous κ _).add hB

/-- Existence on the full matched interval, including L = 0. -/
theorem exists_transfer_close (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {R : ℝ → ℝ} {m L ε κ : ℝ},
      Clock.Evolution L A → Clock.Close M m L ε A R →
      Clock.error M L ε ≤ 1/2 → κ ≠ 0 →
      ∃ P Q : ℝ → Op,
        IsTransfer (full (Clock.matched L A R) (fun s => exp (-s)) κ) P (-L) L ∧
        IsTransfer (model (taub m) (fun s => exp (-s)) κ) Q (-L) L ∧
        ∀ t ∈ Icc (-L) L, ‖P t - Q t‖ ≤ C*Clock.error M L ε*(t+L)*exp (C*(t+L)) := by
  obtain ⟨C,hC,H⟩ := Clock.transfer M
  refine ⟨C,hC,?_⟩
  intro A R m L ε κ hs h hδ hk
  have hab := neg_le_self h.length
  obtain ⟨P,hP⟩ := exists_transfer hab (matched_continuous hs h hδ hk)
  obtain ⟨Q,hQ⟩ := exists_transfer hab (model_continuous m κ _)
  exact ⟨P,Q,hP,hQ,H h hδ hk hP hQ⟩

/-- Central four-error criterion. Neither the transfer operators nor
the closeness estimates away from the center are hypotheses. -/
theorem exists_transfer_center (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {R : ℝ → ℝ} {m L ε : ℝ},
      |m| ≤ M → 0 ≤ L → Clock.Evolution L A →
      ContinuousOn R (Clock.window L) → R 0 = 1 →
      (∀ u ∈ Clock.source L, |(A u).e| < 1 → HasDerivAt R (-(A u).c / (1-(A u).e^2)) u) →
      ‖(A 0).U - Background.taub m 0‖ ≤ ε → |(A 0).e| ≤ ε →
      |(A 0).N| ≤ ε → |(A 0).c - 1| ≤ ε →
      (8+4*M^2)*ε*exp (((Background.K M : ℝ)+1)*(L+2)) ≤ 1/2 →
      ∀ κ : ℝ, κ ≠ 0 →
      ∃ P Q : ℝ → Op,
        IsTransfer (full (Clock.matched L A R) (fun s => exp (-s)) κ) P (-L) L ∧
        IsTransfer (model (taub m) (fun s => exp (-s)) κ) Q (-L) L ∧
        ∀ t ∈ Icc (-L) L, ‖P t - Q t‖ ≤
          C*Clock.error M L (ε * exp (Background.K M * (L+2)))*(t+L)*exp (C*(t+L)) := by
  obtain ⟨C,hC,H⟩ := exists_transfer_close M
  refine ⟨C,hC,?_⟩
  intro A R m L ε hm hL hs hR h₀ dR hU he hN hc hsmall κ hk
  obtain ⟨h,hδ⟩ := Clock.of_center_sharp hm hL hs hR h₀ dR hU he hN hc hsmall
  exact H hs h hδ hk

end Transition.Uniform
