module
public import Transition.Propagate
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition
open Set Filter Metric
open scoped NNReal Topology

/-! ## Continuous coefficients on a finite interval

Picard–Lindelöf on a ball of radius ‖x‖ gives a step size depending only
on the coefficient bound. Bisecting the interval and gluing the strong
solutions gives a continuous operator-valued solution, even for large
skew terms.
-/

section Algebra
variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R]
variable {A : ℝ → R} {a b c K : ℝ}

private theorem short_solution (x : R) (hab : a ≤ b) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hsmall : 2 * K * (b - a) ≤ 1) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  let k : ℝ≥0 := ⟨K, hK⟩
  let r : ℝ≥0 := ⟨‖x‖, norm_nonneg _⟩
  let L : ℝ≥0 := ⟨K * (2 * ‖x‖), mul_nonneg hK (mul_nonneg zero_le_two (norm_nonneg _))⟩
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have hp : IsPicardLindelof (fun t y => A t * y) t₀ x r 0 L k := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro y _ z _
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hn t ht) (norm_nonneg _))
    · intro y _
      exact hA.mul continuousOn_const
    · intro t ht y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      have hy' : ‖y‖ ≤ 2 * ‖x‖ := by
        change ‖y - x‖ ≤ ‖x‖ at hy
        linarith only [norm_le_norm_sub_add y x, hy]
      exact (norm_mul_le _ _).trans (mul_le_mul (hn t ht) hy' (norm_nonneg _) hK)
    · change K * (2 * ‖x‖) * max (b - a) (a - a) ≤ ‖x‖ - (0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero]
      linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace R] in
private theorem join_solution {u v : ℝ → R} (hac : a ≤ c) (hcb : c ≤ b) (hc : v c = u c)
    (hu : ∀ t ∈ Icc a c, HasDerivWithinAt u (A t * u t) (Icc a c) t)
    (hv : ∀ t ∈ Icc c b, HasDerivWithinAt v (A t * v t) (Icc c b) t) :
    ∃ w : ℝ → R, w a = u a ∧ ∀ t ∈ Icc a b, HasDerivWithinAt w (A t * w t) (Icc a b) t := by
  let w (t : ℝ) := if t ≤ c then u t else v t
  have hl : EqOn w u (Icc a c) := fun _ h => ite_eq_left h.2
  have hr : EqOn w v (Icc c b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact (ite_eq_left le_rfl).trans hc.symm
    · exact ite_eq_right h.not_ge
  have left (t) (ht : t ∈ Icc a c) :
      HasDerivWithinAt w (A t * w t) (Icc a c) t := by
    rw [hl ht]
    exact (hu t ht).congr (fun _ hx => hl hx) (hl ht)
  have right (t) (ht : t ∈ Icc c b) :
      HasDerivWithinAt w (A t * w t) (Icc c b) t := by
    rw [hr ht]
    exact (hv t ht).congr (fun _ hx => hr hx) (hr ht)
  refine ⟨w, hl ⟨le_rfl, hac⟩, ?_⟩
  intro t ht
  rcases lt_trichotomy t c with h|rfl|h
  · apply (left t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with s hs hs' using ⟨hs.1, le_of_lt hs'⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (left _ ⟨hac, le_rfl⟩).union (right _ ⟨le_rfl, hcb⟩)
  · apply (right t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hs' using ⟨le_of_lt hs', hs.2⟩

private theorem solution_steps (n : ℕ) (x : R) (hab : a ≤ b) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hl : 2 * K * (b - a) ≤ n + 1) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  induction n generalizing a b x with
  | zero =>
    exact short_solution x hab hK hA hn (by simpa using hl)
  | succ n ih =>
    let c := (a + b) / 2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    have h₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
    have h₂ : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
    rw [Nat.cast_succ] at hl
    have h₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    obtain ⟨u, hu, du⟩ := ih x hac (hA.mono h₁) (fun t ht => hn t (h₁ ht))
      (by unfold c; linarith only [hl, h₀])
    obtain ⟨v, hv, dv⟩ := ih (u c) hcb (hA.mono h₂) (fun t ht => hn t (h₂ ht))
      (by unfold c; linarith only [hl, h₀])
    obtain ⟨w, hw, dw⟩ := join_solution hac hcb hv du dv
    exact ⟨w, hw.trans hu, dw⟩

/-- A noncommutative linear IVP on a finite interval, with derivatives
within the interval at both endpoints. -/
theorem exists_mul_solution (x : R) (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  obtain ⟨K, hn⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hK := (norm_nonneg _).trans (hn a ⟨le_rfl, hab⟩)
  obtain ⟨n, hl⟩ := exists_nat_gt (2 * K * (b - a))
  exact solution_steps n x hab hK hA hn (hl.le.trans (le_add_of_nonneg_right zero_le_one))

end Algebra

section Hilbert
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
variable {a b : ℝ} {A U V : ℝ → E →L[𝕜] E}

/-- A transfer exists for any norm-continuous coefficient on a compact
interval, including the degenerate interval. -/
theorem exists_transfer_deriv (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ U, IsTransfer A U a b ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt U ((A t).comp (U t)) (Icc a b) t := by
  obtain ⟨U, hi, hU⟩ := exists_mul_solution (ContinuousLinearMap.id 𝕜 E) hab hA
  have hc : ContinuousOn U (Icc a b) := fun t ht => (hU t ht).continuousWithinAt
  refine ⟨U, ⟨hi, fun x => ⟨hc.clm_apply continuousOn_const, ?_⟩⟩, hU⟩
  intro t ht
  let ev : (E →L[𝕜] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ
  have d := (hU t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)
  exact ev.hasFDerivAt.comp_hasDerivWithinAt t d

theorem exists_transfer (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ U, IsTransfer A U a b := by
  obtain ⟨U, hU, _⟩ := exists_transfer_deriv hab hA
  exact ⟨U, hU⟩

omit [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] in
theorem IsTransfer.eqOn (hU : IsTransfer A U a b) (hV : IsTransfer A V a b)
    (hA : ContinuousOn A (Icc a b)) : EqOn U V (Icc a b) := by
  obtain ⟨K, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hK := energyBound_of_norm_le (A := A) (a := a) (b := b) (K := K)
    (fun t ht => h t (Ico_subset_Icc_self ht))
  intro t ht
  have he := transfer_sub_le hK hK (δ := 0) le_rfl (by simp) hU hV ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

/-- For continuous coefficients the strong solution operator is
differentiable in operator norm throughout the interval. -/
theorem IsTransfer.hasDerivWithinAt (hU : IsTransfer A U a b)
    (hA : ContinuousOn A (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt U ((A t).comp (U t)) (Icc a b) t := by
  obtain ⟨V, hV, hd⟩ := exists_transfer_deriv (ht.1.trans ht.2) hA
  have he := hU.eqOn hV hA
  rw [he ht]
  exact (hd t ht).congr (fun _ hx => he hx) (he ht)

/-- Every input gives a solution, unique as a function on the interval. -/
theorem exists_solution (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ SolvesOn A u a b ∧
      ∀ v, v a = x → SolvesOn A v a b → EqOn u v (Icc a b) := by
  obtain ⟨U, hU⟩ := exists_transfer hab hA
  have hi : U a x = x := by rw [hU.initial, ContinuousLinearMap.id_apply]
  refine ⟨_, hi, hU.solves x, ?_⟩
  intro v hv hsol t ht
  obtain ⟨K, h⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hK := energyBound_of_norm_le (A := A) (a := a) (b := b) (K := K)
    (fun s hs => h s (Ico_subset_Icc_self hs))
  have he := SolvesOn.norm_sub_le hK hK (δ := 0) le_rfl (by simp)
    (hU.solves x) hsol (hi.trans hv.symm) ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

end Hilbert

section Fourier
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
variable [IsScalarTower ℝ ℂ F] [CompleteSpace F]
variable {P : F →L[ℂ] F} {ξ : ℝ → ℝ} {R S : ℝ → F →L[ℂ] F}
variable {a b K δ : ℝ}

/-- The size of the real frequency can affect the construction of the
solution, but it does not enter the final comparison estimate. -/
theorem exists_fourier_comparison
    (hab : a ≤ b) (hP : IsSelfAdjoint P) (hξ : ContinuousOn ξ (Icc a b))
    (hcR : ContinuousOn R (Icc a b)) (hcS : ContinuousOn S (Icc a b))
    (hR : ∀ t ∈ Ico a b, ‖R t‖ ≤ K) (hS : ∀ t ∈ Ico a b, ‖S t‖ ≤ K)
    (hδ : 0 ≤ δ) (hRS : ∀ t ∈ Ico a b, ‖R t - S t‖ ≤ δ) :
    ∃ U V, IsTransfer (fourierGenerator P ξ R) U a b ∧
      IsTransfer (fourierGenerator P ξ S) V a b ∧
      ∀ t ∈ Icc a b, ‖U t - V t‖ ≤ δ * (t - a) * Real.exp (K * (t - a)) := by
  have h : ContinuousOn (fun s => (Complex.I * (ξ s : ℂ)) • P) (Icc a b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hξ)).smul
      continuousOn_const
  obtain ⟨U, hu⟩ := exists_transfer (A := fourierGenerator P ξ R) hab (h.add hcR)
  obtain ⟨V, hv⟩ := exists_transfer (A := fourierGenerator P ξ S) hab (h.add hcS)
  exact ⟨U, V, hu, hv, fun _ ht => fourier_transfer_sub_le hP hR hS hδ hRS hu hv ht⟩

end Fourier
end Transition
