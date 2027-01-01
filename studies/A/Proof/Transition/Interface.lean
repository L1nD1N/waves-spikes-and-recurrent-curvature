module
public import Transition.Propagate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition
open Set Filter Real
open scoped Topology

/-! ## Comparison in moving input and output coordinates

The maps and the reference solution can vary with the interval. We first
compare the two outputs on a finite interval, then absorb the duration
into an arbitrarily small extra exponential rate.
-/

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [NormedSpace ℝ E]
variable {𝔽 X Y : Type*} [NontriviallyNormedField 𝔽]
variable [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y]
variable {a b M N K δ η : ℝ} {u v : ℝ → E}
variable {A B U V : ℝ → E →L[𝕜] E}

section Observation
variable [NormedSpace 𝔽 E] [NormedSpace 𝔽 Y]

/-- Comparison with different initial data and different readouts. -/
theorem readout_sub_le (hA : EnergyBound A K a b) (hB : EnergyBound B K a b)
    (hδ : 0 ≤ δ) (hAB : ∀ t ∈ Ico a b, ‖A t - B t‖ ≤ δ)
    (hu : SolvesOn A u a b) (hv : SolvesOn B v a b)
    (hx : ‖v a‖ ≤ M) (hxy : ‖u a - v a‖ ≤ δ * M)
    {R S : E →L[𝔽] Y} (hR : ‖R‖ ≤ N) (hRS : ‖R - S‖ ≤ δ * N)
    (hab : a ≤ b) :
    ‖R (u b) - S (v b)‖ ≤ M * N * δ * (2 + (b - a)) * exp (K * (b - a)) := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hN := (norm_nonneg _).trans hR
  have hL : 0 ≤ b - a := sub_nonneg.mpr hab
  have hd : ‖u b - v b‖ ≤ (δ * M + δ * M * (b - a)) * exp (K * (b - a)) := by
    refine (SolvesOn.norm_sub_le_of_initial hA hB hδ hAB hu hv hb).trans ?_
    exact mul_le_mul_of_nonneg_right (add_le_add hxy (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx hδ) hL)) (exp_pos _).le
  have he : ‖v b‖ ≤ exp (K * (b - a)) * M :=
    (hv.norm_le hB hb).trans (mul_le_mul_of_nonneg_left hx (exp_pos _).le)
  calc
    _ = ‖R (u b - v b) + (R - S) (v b)‖ := by rw [map_sub, sub_apply, sub_add_sub_cancel]
    _ ≤ ‖R (u b - v b)‖ + ‖(R - S) (v b)‖ := norm_add_le _ _
    _ ≤ N * ((δ * M + δ * M * (b - a)) * exp (K * (b - a))) +
        δ * N * (exp (K * (b - a)) * M) := by
      exact add_le_add
        ((R.le_of_opNorm_le hR _).trans (mul_le_mul_of_nonneg_left hd hN))
        (((R - S).le_of_opNorm_le hRS _).trans
          (mul_le_mul_of_nonneg_left he (mul_nonneg hδ hN)))
    _ = _ := by ring

end Observation

section Operator
variable [NormedSpace 𝕜 Y]

/-- Full input to output operator comparison. P and Q act before evolution,
R and S act after it. Only Q and R themselves need size bounds. -/
theorem interface_sub_le (hA : EnergyBound A K a b) (hB : EnergyBound B K a b)
    (hδ : 0 ≤ δ) (hAB : ∀ t ∈ Ico a b, ‖A t - B t‖ ≤ δ)
    (hU : IsTransfer A U a b) (hV : IsTransfer B V a b)
    {P Q : X →L[𝕜] E} (hQ : ‖Q‖ ≤ M) (hPQ : ‖P - Q‖ ≤ δ * M)
    {R S : E →L[𝕜] Y} (hR : ‖R‖ ≤ N) (hRS : ‖R - S‖ ≤ δ * N)
    (hab : a ≤ b) :
    ‖R.comp ((U b).comp P) - S.comp ((V b).comp Q)‖ ≤
      M * N * δ * (2 + (b - a)) * exp (K * (b - a)) := by
  have hM := (norm_nonneg _).trans hQ
  have hN := (norm_nonneg _).trans hR
  have hL := sub_nonneg.mpr hab
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hx : ‖V a (Q x)‖ ≤ M * ‖x‖ := by
    rw [hV.initial, ContinuousLinearMap.id_apply]
    exact Q.le_of_opNorm_le hQ _
  have hxy : ‖U a (P x) - V a (Q x)‖ ≤ δ * (M * ‖x‖) := by
    rw [hU.initial, hV.initial, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply,
      ← mul_assoc]
    exact (P - Q).le_of_opNorm_le hPQ _
  have h := readout_sub_le hA hB hδ hAB (hU.solves (P x)) (hV.solves (Q x))
    hx hxy hR hRS hab
  exact h.trans_eq (by ring)

end Operator

/-- Absorb the duration into any positive margin in the exponent. -/
theorem absorb_length {L : ℝ} (hL : 0 ≤ L) (hη : 0 < η) :
    2 + L ≤ (2 + η⁻¹) * exp (η * L) := by
  have he := add_one_le_exp (η * L)
  have he' : 1 ≤ exp (η * L) := (le_add_of_nonneg_left (mul_nonneg hη.le hL)).trans he
  have hl : L ≤ η⁻¹ * exp (η * L) := by
    rw [le_inv_mul_iff₀ hη]
    exact (le_add_of_nonneg_right zero_le_one).trans he
  rw [add_mul]
  exact add_le_add (by linarith only [he']) hl

/-- A quantitative convergence criterion with an arbitrarily small
exponential margin. Neither the interval nor the reference is fixed. -/
theorem tendsto_of_transfer_error {f g : ℕ → Y} {y : Y} {L δ : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hL : ∀ n, 0 ≤ L n) (hδ : ∀ n, 0 ≤ δ n)
    (h : ∀ n, ‖f n - g n‖ ≤ C * δ n * (2 + L n) * exp (K * L n))
    (hη : 0 < η)
    (hd : Tendsto (fun n => δ n * exp ((K + η) * L n)) atTop (𝓝 0))
    (hg : Tendsto g atTop (𝓝 y)) : Tendsto f atTop (𝓝 y) := by
  have he : Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hh := hd.const_mul (C * (2 + η⁻¹))
    rw [mul_zero] at hh
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).trans ?_) hh
    calc
      _ ≤ C * δ n * ((2 + η⁻¹) * exp (η * L n)) * exp (K * L n) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (absorb_length (hL n) hη) (mul_nonneg hC (hδ n)))
          (exp_pos _).le
      _ = _ := by rw [add_mul K η, exp_add]; ring
  simpa only [zero_add, sub_add_cancel] using he.add hg

section Sequences
variable [NormedSpace 𝕜 Y]

/-- Comparison of transfer matrices in moving coordinates with exponential
envelopes of rates p and q. The limiting reference operator is arbitrary. -/
theorem tendsto_interface
    {A B U V : ℕ → ℝ → E →L[𝕜] E}
    {P Q : ℕ → X →L[𝕜] E} {R S : ℕ → E →L[𝕜] Y}
    {a b δ : ℕ → ℝ} {p q : ℝ} {T : X →L[𝕜] Y}
    (hab : ∀ n, a n ≤ b n)
    (hA : ∀ n, EnergyBound (A n) K (a n) (b n))
    (hB : ∀ n, EnergyBound (B n) K (a n) (b n))
    (hδ : ∀ n, 0 ≤ δ n)
    (hAB : ∀ n, ∀ t ∈ Ico (a n) (b n), ‖A n t - B n t‖ ≤ δ n)
    (hU : ∀ n, IsTransfer (A n) (U n) (a n) (b n))
    (hV : ∀ n, IsTransfer (B n) (V n) (a n) (b n))
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hQ : ∀ n, ‖Q n‖ ≤ M * exp (p * (b n - a n)))
    (hPQ : ∀ n, ‖P n - Q n‖ ≤ δ n * (M * exp (p * (b n - a n))))
    (hR : ∀ n, ‖R n‖ ≤ N * exp (q * (b n - a n)))
    (hRS : ∀ n, ‖R n - S n‖ ≤ δ n * (N * exp (q * (b n - a n))))
    (hη : 0 < η)
    (hd : Tendsto (fun n => δ n * exp ((K + p + q + η) * (b n - a n))) atTop (𝓝 0))
    (href : Tendsto (fun n => (S n).comp ((V n (b n)).comp (Q n))) atTop (𝓝 T)) :
    Tendsto (fun n => (R n).comp ((U n (b n)).comp (P n))) atTop (𝓝 T) := by
  refine tendsto_of_transfer_error (K := K + p + q)
    (mul_nonneg hM hN) (fun n => sub_nonneg.mpr (hab n)) hδ ?_ hη hd href
  intro n
  have h := interface_sub_le (hA n) (hB n) (hδ n) (hAB n) (hU n) (hV n)
    (hQ n) (hPQ n) (hR n) (hRS n) (hab n)
  refine h.trans_eq ?_
  rw [add_mul (K + p) q, add_mul K p, exp_add, exp_add]
  ring

end Sequences

section Fourier

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedSpace ℝ F]
variable [CompleteSpace F] [NormedSpace 𝔽 F] [NormedSpace 𝔽 Y]

/-- Directional convergence of weighted readouts on [-L,0]. The same
frequency and self-adjoint principal map occur in both equations. The
readout can be real-linear even for complex-valued solutions. The initial
data may vary and the reference solution needs only its observed limit. -/
theorem tendsto_fourier_readout
    {P : F →L[ℂ] F} {ξ : ℕ → ℝ → ℝ} {A B : ℕ → ℝ → F →L[ℂ] F}
    {u v : ℕ → ℝ → F} {R S : ℕ → F →L[𝔽] Y} {w : ℕ → 𝔽}
    {L δ : ℕ → ℝ} {γ : ℝ} {y : Y}
    (hP : IsSelfAdjoint P)
    (hL : ∀ n, 0 ≤ L n)
    (hA : ∀ n, ∀ t ∈ Ico (-L n) 0, ‖A n t‖ ≤ K)
    (hB : ∀ n, ∀ t ∈ Ico (-L n) 0, ‖B n t‖ ≤ K)
    (hδ : ∀ n, 0 ≤ δ n)
    (hAB : ∀ n, ∀ t ∈ Ico (-L n) 0, ‖A n t - B n t‖ ≤ δ n)
    (hu : ∀ n, SolvesOn (fourierGenerator P (ξ n) (A n)) (u n) (-L n) 0)
    (hv : ∀ n, SolvesOn (fourierGenerator P (ξ n) (B n)) (v n) (-L n) 0)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hx : ∀ n, ‖v n (-L n)‖ ≤ M)
    (hxy : ∀ n, ‖u n (-L n) - v n (-L n)‖ ≤ δ n * M)
    (hR : ∀ n, ‖R n‖ ≤ N) (hRS : ∀ n, ‖R n - S n‖ ≤ δ n * N)
    (hw : ∀ n, ‖w n‖ ≤ exp (γ * L n))
    (hη : 0 < η)
    (hd : Tendsto (fun n => δ n * exp ((K + γ + η) * L n)) atTop (𝓝 0))
    (href : Tendsto (fun n => w n • S n (v n 0)) atTop (𝓝 y)) :
    Tendsto (fun n => w n • R n (u n 0)) atTop (𝓝 y) := by
  refine tendsto_of_transfer_error (K := K + γ) (mul_nonneg hM hN) hL hδ ?_ hη hd href
  intro n
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP
  have h := readout_sub_le
    (energyBound_fourier hs (energyBound_of_norm_le (hA n)) (ξ n))
    (energyBound_fourier hs (energyBound_of_norm_le (hB n)) (ξ n))
    (hδ n) (fun t ht => by
      simpa only [fourierGenerator, add_sub_add_left_eq_sub] using hAB n t ht)
    (hu n) (hv n) (hx n) (hxy n) (hR n) (hRS n) (neg_nonpos.mpr (hL n))
  rw [zero_sub, neg_neg] at h
  rw [← smul_sub, norm_smul]
  refine (mul_le_mul (hw n) h (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  rw [add_mul K γ, exp_add]
  ring

end Fourier
end Transition
