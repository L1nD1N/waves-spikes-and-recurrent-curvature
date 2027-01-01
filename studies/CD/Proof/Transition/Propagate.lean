module
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition
open Set Real

/-! ## Energy comparison for time-dependent linear systems

The energy growth rate only sees the Hermitian part of the generator.
The right derivative formulation allows endpoints and piecewise smooth
coefficients. The estimates apply to any given solutions on the interval.
-/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedSpace ℝ E]
variable {a b K M δ : ℝ}

private theorem energy_deriv (𝕜 : Type*) [RCLike 𝕜] [InnerProductSpace 𝕜 E]
    {u : ℝ → E} {t : ℝ} {w : E} (h : HasDerivWithinAt u w (Ici t) t) :
    HasDerivWithinAt (fun s => ‖u s‖ ^ 2)
      (2 * RCLike.re (inner 𝕜 w (u t))) (Ici t) t := by
  have hd := (RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp_hasDerivWithinAt t (h.inner 𝕜 h)
  change HasDerivWithinAt (fun s => RCLike.re (inner 𝕜 (u s) (u s)))
    (RCLike.re (inner 𝕜 (u t) w + inner 𝕜 w (u t))) (Ici t) t at hd
  simpa only [inner_self_eq_norm_sq, map_add, inner_re_symm (u t) w, two_mul] using hd

private def barrier (a K r M ε t : ℝ) : ℝ :=
  (r + ε + (M + ε) * (t - a)) * exp (K * (t - a))

private theorem barrier_deriv (a K r M ε t : ℝ) :
    HasDerivAt (fun s => barrier a K r M ε s ^ 2)
      (2 * barrier a K r M ε t *
        (K * barrier a K r M ε t + (M + ε) * exp (K * (t - a)))) t := by
  have d := (hasDerivAt_id' t).sub_const a
  have h := (((d.const_mul (M + ε)).const_add (r + ε)).fun_mul
    (d.const_mul K).exp).pow 2
  convert! h using 1
  unfold barrier
  ring

private theorem barrier_pos {r ε t : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M) (he : 0 < ε)
    (ht : a ≤ t) (K : ℝ) : 0 < barrier a K r M ε t := by
  unfold barrier
  have : 0 ≤ t - a := sub_nonneg.mpr ht
  positivity

/-- A one-sided energy estimate with source envelope M exp(K(t - a)).
Compare squares against a strictly positive barrier, then send ε to zero.
This argument includes zeros of u and negative growth rates K. -/
theorem norm_le_of_energy {u u' : ℝ → E} (hM : 0 ≤ M)
    (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (he : ∀ t ∈ Ico a b, RCLike.re (inner 𝕜 (u' t) (u t)) ≤
      K * ‖u t‖ ^ 2 + M * exp (K * (t - a)) * ‖u t‖) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ (‖u a‖ + M * (t - a)) * exp (K * (t - a)) := by
  intro t ht
  have bound : ∀ ε ∈ Ioi (0 : ℝ), ‖u t‖ ≤ barrier a K ‖u a‖ M ε t := by
    intro ε hε
    change 0 < ε at hε
    refine (sq_le_sq₀ (norm_nonneg _) (barrier_pos (norm_nonneg _) hM hε ht.1 K).le).mp ?_
    have d : ∀ s ∈ Ico a b, HasDerivWithinAt (fun x => ‖u x‖ ^ 2)
        (2 * RCLike.re (inner 𝕜 (u' s) (u s))) (Ici s) s :=
      fun s hs => energy_deriv 𝕜 (hd s hs)
    refine image_le_of_deriv_right_lt_deriv_boundary (hc.norm.pow 2) d ?_
      (barrier_deriv a K ‖u a‖ M ε) ?_ ht
    · simp only [barrier, sub_self, mul_zero, add_zero, exp_zero, mul_one]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (le_add_of_nonneg_right hε.le)
    · intro s hs hs'
      have hB := barrier_pos (norm_nonneg (u a)) hM hε hs.1 K
      have eq := (sq_eq_sq₀ (norm_nonneg (u s)) hB.le).mp hs'
      have h := he s hs
      rw [eq] at h
      linarith only [h, mul_pos (mul_pos hε (exp_pos (K * (s - a)))) hB]
  have cont : Continuous (fun ε => barrier a K ‖u a‖ M ε t) := by
    unfold barrier
    fun_prop
  have h := continuousWithinAt_const.closure_le (by simp : (0 : ℝ) ∈ closure (Ioi 0))
    cont.continuousWithinAt bound
  simpa only [barrier, add_zero] using h

/-- A strong solution with a right derivative in the half-open interval. -/
structure SolvesOn (A : ℝ → E →L[𝕜] E) (u : ℝ → E) (a b : ℝ) : Prop where
  cont : ContinuousOn u (Icc a b)
  deriv : ∀ t ∈ Ico a b, HasDerivWithinAt u (A t (u t)) (Ici t) t

/-- A solution operator normalized at the left endpoint. -/
structure IsTransfer (A U : ℝ → E →L[𝕜] E) (a b : ℝ) : Prop where
  initial : U a = ContinuousLinearMap.id 𝕜 E
  solves : ∀ x : E, SolvesOn A (fun t => U t x) a b

/-- Only the real part of the quadratic form enters this hypothesis. -/
def EnergyBound (A : ℝ → E →L[𝕜] E) (K a b : ℝ) : Prop :=
  ∀ t ∈ Ico a b, ∀ x : E, RCLike.re (inner 𝕜 (A t x) x) ≤ K * ‖x‖ ^ 2

variable {A B U V : ℝ → E →L[𝕜] E} {u v : ℝ → E}

theorem SolvesOn.norm_le (hu : SolvesOn A u a b) (hA : EnergyBound A K a b)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖u t‖ ≤ exp (K * (t - a)) * ‖u a‖ := by
  have h := norm_le_of_energy (𝕜 := 𝕜) (K := K) (M := 0) le_rfl hu.cont hu.deriv
    (fun s hs => by simpa only [zero_mul, add_zero] using hA s hs (u s)) t ht
  rw [zero_mul, add_zero, mul_comm] at h
  exact h

/-- Stability allowing a discrepancy in the initial data. -/
theorem SolvesOn.norm_sub_le_of_initial (hA : EnergyBound A K a b) (hB : EnergyBound B K a b)
    (hδ : 0 ≤ δ) (hAB : ∀ s ∈ Ico a b, ‖A s - B s‖ ≤ δ)
    (hu : SolvesOn A u a b) (hv : SolvesOn B v a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t - v t‖ ≤ (‖u a - v a‖ + δ * ‖v a‖ * (t - a)) * exp (K * (t - a)) := by
  have hd : ∀ s ∈ Ico a b, HasDerivWithinAt (fun x => u x - v x)
      (A s (u s) - B s (v s)) (Ici s) s :=
    fun s hs => (hu.deriv s hs).fun_sub (hv.deriv s hs)
  refine norm_le_of_energy (𝕜 := 𝕜) (K := K) (M := δ * ‖v a‖)
    (mul_nonneg hδ (norm_nonneg _)) (hu.cont.fun_sub hv.cont) hd ?_ t ht
  intro s hs
  have he : A s (u s) - B s (v s) = A s (u s - v s) + (A s - B s) (v s) := by
    rw [map_sub, sub_apply, sub_add_sub_cancel]
  have hw : ‖(A s - B s) (v s)‖ ≤ δ * ‖v a‖ * exp (K * (s - a)) := by
    calc
      _ ≤ δ * ‖v s‖ := (A s - B s).le_of_opNorm_le (hAB s hs) _
      _ ≤ δ * (exp (K * (s - a)) * ‖v a‖) :=
        mul_le_mul_of_nonneg_left (hv.norm_le hB (Ico_subset_Icc_self hs)) hδ
      _ = _ := by ring
  rw [he, inner_add_left, map_add]
  exact add_le_add (hA s hs _)
    ((re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))

/-- The common-data perturbation bound, uniform in any common skew part. -/
theorem SolvesOn.norm_sub_le (hA : EnergyBound A K a b) (hB : EnergyBound B K a b)
    (hδ : 0 ≤ δ) (hAB : ∀ s ∈ Ico a b, ‖A s - B s‖ ≤ δ)
    (hu : SolvesOn A u a b) (hv : SolvesOn B v a b) (hi : u a = v a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t - v t‖ ≤ δ * (t - a) * exp (K * (t - a)) * ‖v a‖ := by
  have h := SolvesOn.norm_sub_le_of_initial hA hB hδ hAB hu hv ht
  rw [hi, sub_self, norm_zero, zero_add] at h
  exact h.trans_eq (by ring)

theorem IsTransfer.norm_le (hU : IsTransfer A U a b) (hA : EnergyBound A K a b)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖U t‖ ≤ exp (K * (t - a)) := by
  apply (U t).opNorm_le_bound (exp_pos _).le
  intro x
  simpa only [hU.initial, ContinuousLinearMap.id_apply] using (hU.solves x).norm_le hA ht

/-- Operator norm comparison of the normalized transfer matrices. -/
theorem transfer_sub_le (hA : EnergyBound A K a b) (hB : EnergyBound B K a b)
    (hδ : 0 ≤ δ) (hAB : ∀ s ∈ Ico a b, ‖A s - B s‖ ≤ δ)
    (hU : IsTransfer A U a b) (hV : IsTransfer B V a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖U t - V t‖ ≤ δ * (t - a) * exp (K * (t - a)) := by
  have : 0 ≤ t - a := sub_nonneg.mpr ht.1
  apply (U t - V t).opNorm_le_bound (by positivity)
  intro x
  have h := SolvesOn.norm_sub_le hA hB hδ hAB (hU.solves x) (hV.solves x)
    (by rw [hU.initial, hV.initial]) ht
  simpa only [hV.initial, ContinuousLinearMap.id_apply, sub_apply] using h

omit [NormedSpace ℝ E] in
theorem energyBound_of_norm_le (h : ∀ s ∈ Ico a b, ‖A s‖ ≤ K) :
    EnergyBound A K a b := by
  intro t ht x
  rw [sq, ← mul_assoc]
  exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((A t).le_of_opNorm_le (h t ht) x) (norm_nonneg _))

/-- Ordinary differentiable solutions in particular satisfy the right derivative
convention used here. -/
theorem SolvesOn.of_hasDerivAt
    (h : ∀ s ∈ Icc a b, HasDerivAt u (A s (u s)) s) : SolvesOn A u a b :=
  ⟨fun s hs => (h s hs).continuousAt.continuousWithinAt,
    fun s hs => (h s (Ico_subset_Icc_self hs)).hasDerivWithinAt⟩

/-- The operator ODE with identity initial value yields a transfer in the
strong sense used above. -/
theorem IsTransfer.of_hasDerivAt [IsScalarTower ℝ 𝕜 E]
    (hi : U a = ContinuousLinearMap.id 𝕜 E)
    (hu : ∀ s ∈ Icc a b, HasDerivAt U ((A s).comp (U s)) s) : IsTransfer A U a b := by
  refine ⟨hi, fun x => SolvesOn.of_hasDerivAt ?_⟩
  intro s hs
  let ev : (E →L[𝕜] E) →L[ℝ] E :=
    (ContinuousLinearMap.apply 𝕜 E x).restrictScalars ℝ
  exact ev.hasFDerivAt.comp_hasDerivAt s (hu s hs)

section Fourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
variable {P : F →L[ℂ] F} {R S U V : ℝ → F →L[ℂ] F} {ξ : ℝ → ℝ}

/-- The real multiplier ξ can depend on time and need not be bounded uniformly. -/
def fourierGenerator (P : F →L[ℂ] F) (ξ : ℝ → ℝ) (R : ℝ → F →L[ℂ] F) :
    ℝ → F →L[ℂ] F := fun s => (Complex.I * (ξ s : ℂ)) • P + R s

omit [NormedSpace ℝ F] in
theorem energyBound_fourier (hP : P.toLinearMap.IsSymmetric)
    (hR : EnergyBound R K a b) (ξ : ℝ → ℝ) :
    EnergyBound (fourierGenerator P ξ R) K a b := by
  intro t ht x
  have him : (inner ℂ (P x) x).im = 0 := hP.im_inner_apply_self x
  have hz : RCLike.re (inner ℂ ((Complex.I * (ξ t : ℂ)) • P x) x) = 0 := by
    rw [inner_smul_left]
    change (star (Complex.I * (ξ t : ℂ)) * inner ℂ (P x) x).re = 0
    simp [Complex.mul_re, Complex.mul_im, him]
  rw [fourierGenerator, add_apply, smul_apply, inner_add_left,
    map_add, hz, zero_add]
  exact hR t ht x

/-- For individual solutions no operator realization of the transfer is needed. -/
theorem fourier_solution_sub_le [CompleteSpace F] (hP : IsSelfAdjoint P)
    (hR : ∀ s ∈ Ico a b, ‖R s‖ ≤ K) (hS : ∀ s ∈ Ico a b, ‖S s‖ ≤ K)
    (hδ : 0 ≤ δ) (hRS : ∀ s ∈ Ico a b, ‖R s - S s‖ ≤ δ)
    {u v : ℝ → F} (hu : SolvesOn (fourierGenerator P ξ R) u a b)
    (hv : SolvesOn (fourierGenerator P ξ S) v a b) (hi : u a = v a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖u t - v t‖ ≤ δ * (t - a) * exp (K * (t - a)) * ‖v a‖ := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
  apply SolvesOn.norm_sub_le (energyBound_fourier hs (energyBound_of_norm_le hR) ξ)
    (energyBound_fourier hs (energyBound_of_norm_le hS) ξ) hδ _ hu hv hi ht
  intro s h
  simpa only [fourierGenerator, add_sub_add_left_eq_sub] using hRS s h

/-- Uniform transfer estimate for two systems with the same imaginary
self-adjoint principal term and different bounded lower order terms. -/
theorem fourier_transfer_sub_le [CompleteSpace F] (hP : IsSelfAdjoint P)
    (hR : ∀ s ∈ Ico a b, ‖R s‖ ≤ K) (hS : ∀ s ∈ Ico a b, ‖S s‖ ≤ K)
    (hδ : 0 ≤ δ) (hRS : ∀ s ∈ Ico a b, ‖R s - S s‖ ≤ δ)
    (hU : IsTransfer (fourierGenerator P ξ R) U a b)
    (hV : IsTransfer (fourierGenerator P ξ S) V a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖U t - V t‖ ≤ δ * (t - a) * exp (K * (t - a)) := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
  apply transfer_sub_le (energyBound_fourier hs (energyBound_of_norm_le hR) ξ)
    (energyBound_fourier hs (energyBound_of_norm_le hS) ξ) hδ _ hU hV ht
  intro s h
  simpa only [fourierGenerator, add_sub_add_left_eq_sub] using hRS s h

end Fourier

end Transition
