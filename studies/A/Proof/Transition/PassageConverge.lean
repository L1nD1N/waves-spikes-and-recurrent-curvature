module
public import Transition.PassageBase

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Filter Set
open scoped Real Topology

/-! On a fixed window the clock error tends to zero with the background
error. The model transfers need no frequency bound to have a limit along
an ultrafilter, since the oscillatory part has zero real energy pairing. -/

variable {f : Filter ℕ} {M m L t : ℝ} {ε : ℕ → ℝ}
    {A : ℕ → ℝ → Base ℝ} {R : ℕ → ℝ → ℝ}

theorem tendsto_clock_error (M L : ℝ) (hε : Tendsto ε f (𝓝 0)) :
    Tendsto (fun i => Clock.error M L (ε i)) f (𝓝 0) := by
  simpa only [Clock.error, Clock.loss, mul_zero, zero_mul] using
    (((hε.const_mul 2).mul_const (Real.exp (L+2))).const_mul (4 + 2*M^2))

/-- The tilt estimate first controls the product h c. The speed estimate
has a strictly positive limiting denominator on each fixed cut. -/
theorem tendsto_point_matched
    (h : ∀ᶠ i in f, Clock.Close M m L (ε i) (A i) (R i))
    (hε : Tendsto ε f (𝓝 0)) (ht : t ∈ Icc (-L) L) :
    Tendsto (fun i => point (Clock.matched L (A i) (R i) t)) f (𝓝 (point (ref m t))) := by
  let a := fun i => Clock.matched L (A i) (R i) t
  have he := tendsto_clock_error M L hε
  have hu : Tendsto (fun i => (a i).U) f (𝓝 (Uniform.taub m t)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    exact h.mono fun _ hi => (hi.near ht).shear
  have hn : Tendsto (fun i => (a i).N) f (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    exact h.mono fun i hi => by simpa [Real.norm_eq_abs] using (hi.near ht).twist
  have hs : Tendsto (fun i => (a i).e) f (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    exact h.mono fun i hi => by simpa [Real.norm_eq_abs] using (hi.near ht).tilt
  have hr : Tendsto (fun i => (a i).c / Real.exp (-t)) f (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he)
    exact h.mono fun i hi => by simpa [Real.norm_eq_abs] using hi.speed_bound_matched ht
  have hp := (Real.exp_pos (-t)).ne'
  have hc : Tendsto (fun i => (a i).c) f (𝓝 (Real.exp (-t))) := by
    simpa only [div_mul_cancel₀ _ hp, one_mul] using hr.mul_const (Real.exp (-t))
  have hh : Tendsto (fun i => (a i).h) f (𝓝 0) := by
    have H := hs.div hc hp
    rw [zero_div] at H
    exact H.congr' ((hc.eventually_ne hp).mono fun i hi => mul_div_cancel_right₀ _ hi)
  exact hu.prodMk_nhds (hc.prodMk_nhds (hh.prodMk_nhds hn))

/-- The complex coordinate denominators stay nonzero near a Taub cut. -/
theorem eventually_pivots_of_tendsto {a : ℕ → Base ℝ} (hm : 0 < m)
    (ha : Tendsto (fun i => point (a i)) f (𝓝 (point (ref m t)))) :
    ∀ᶠ i in f, (a i).toComplex.U 3 ≠ 0 ∧ (a i).toComplex.pivot ≠ 0 := by
  have hu : Tendsto (fun i => (a i).U) f (𝓝 (Uniform.taub m t)) := ha.fst_nhds
  have hc : Tendsto (fun i => (a i).c) f (𝓝 (Real.exp (-t))) := ha.snd_nhds.fst_nhds
  have hh : Tendsto (fun i => (a i).h) f (𝓝 0) := ha.snd_nhds.snd_nhds.fst_nhds
  have hv : Tendsto (fun i => (a i).pivot) f (𝓝 (Uniform.taub m t 3)) := by
    simpa only [Base.pivot, Base.e, zero_mul, add_zero] using
      (hu.apply_nhds 3).add ((hh.mul hc).mul (hu.apply_nhds 1))
  have hw : Uniform.taub m t 3 ≠ 0 :=
    (mul_pos hm (inv_pos.mpr (Real.cosh_pos (m*t)))).ne'
  filter_upwards [(hu.apply_nhds 3).eventually_ne hw, hv.eventually_ne hw] with i hi hj
  refine ⟨Complex.ofReal_ne_zero.mpr hi, ?_⟩
  simpa [Base.toComplex, Base.pivot, Base.e] using Complex.ofReal_ne_zero.mpr hj

theorem eventually_pivots (hm : 0 < m)
    (h : ∀ᶠ i in f, Clock.Close M m L (ε i) (A i) (R i))
    (hε : Tendsto ε f (𝓝 0)) (ht : t ∈ Icc (-L) L) :
    ∀ᶠ i in f, (Clock.matched L (A i) (R i) t).toComplex.U 3 ≠ 0 ∧
      (Clock.matched L (A i) (R i) t).toComplex.pivot ≠ 0 :=
  eventually_pivots_of_tendsto hm (tendsto_point_matched h hε ht)

/-- One norm bound for all frequencies on a fixed window. -/
theorem model_bound (m : ℝ) (hL : 0 ≤ L) :
    ∃ B : ℝ, ∀ {κ : ℝ} {Q : ℝ → Uniform.Op},
      IsTransfer (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ) Q (-L) L →
      ‖Q L‖ ≤ B := by
  have hc : ContinuousOn (fun s => Uniform.reference (Uniform.taub m s)) (Icc (-L) L) := by
    refine (Uniform.model_continuous m 0 (Icc (-L) L)).congr ?_
    intro s _
    simp [Uniform.model, fourierGenerator]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp Uniform.principal_selfAdjoint
  refine ⟨Real.exp (C * (L - -L)), ?_⟩
  intro κ Q hQ
  exact hQ.norm_le (energyBound_fourier hs (energyBound_of_norm_le
    (fun s h => hC s (Ico_subset_Icc_self h))) (fun s => κ * Real.exp (-s)))
    ⟨neg_le_self hL, le_rfl⟩

/-- Compactness of the model endpoint allows arbitrary frequency sequences,
including frequencies escaping to infinity. -/
theorem exists_model_limit {l : Ultrafilter ℕ} {κ : ℕ → ℝ} {Q : ℕ → ℝ → Uniform.Op}
    (hL : 0 ≤ L)
    (hQ : ∀ᶠ i in (l : Filter ℕ), IsTransfer
      (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) (κ i)) (Q i) (-L) L) :
    ∃ P : Uniform.Op, Tendsto (fun i => Q i L) (l : Filter ℕ) (𝓝 P) := by
  let : ProperSpace Uniform.Op := FiniteDimensional.proper ℂ Uniform.Op
  obtain ⟨B,hB⟩ := model_bound m hL
  have hb : ∀ᶠ i in (l : Filter ℕ), Q i L ∈ Metric.closedBall (0 : Uniform.Op) B := by
    exact hQ.mono fun i hi => by simpa [Metric.mem_closedBall] using hB hi
  obtain ⟨P,_,hP⟩ := (isCompact_closedBall (0 : Uniform.Op) B).ultrafilter_le_nhds'
    (l.map (fun i => Q i L)) (Ultrafilter.mem_map.mpr hb)
  rw [Ultrafilter.coe_map] at hP
  exact ⟨P,hP⟩

end Transition.Passage
