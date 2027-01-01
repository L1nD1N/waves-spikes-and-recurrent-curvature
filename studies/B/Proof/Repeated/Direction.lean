module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Instances.Matrix

/-! A common growing subsequence outside one complex hyperplane. -/

@[expose] public section

noncomputable section

namespace Repeated

open Filter
open scoped Matrix.Norms.Elementwise Topology

private theorem growth_of_fourth {a g : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hg : ∀ n, 0 ≤ g n) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, c * a n ≤ g n ^ 4) :
    Tendsto g atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [h, (ha.const_mul_atTop hc).eventually (eventually_ge_atTop (r ^ 4))]
    with n hn hr
  exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (hg n) (hr.trans hn)

/-- One coordinate works on the same subsequence for every vector off a hyperplane.
The lower bound is stated in fourth powers to avoid taking roots. -/
theorem direction_fourth (P : ℕ → Matrix (Fin 4) (Fin 4) ℂ)
    (h : Tendsto (fun n => ‖(P n).det‖) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (i : Fin 4) (L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ), L ≠ 0 ∧
      ∀ v, L v ≠ 0 → ∃ c : ℝ, 0 < c ∧
        ∀ᶠ n in atTop, c * ‖(P (φ n)).det‖ ≤ ‖(P (φ n)).mulVec v i‖ ^ 4 := by
  let Q : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun n => (‖P n‖ : ℂ)⁻¹ • P n
  have hn : ∀ᶠ n in atTop, P n ≠ 0 := by
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with n hn he
    simp [he] at hn
  have hs : ∃ᶠ n in atTop, Q n ∈ Metric.sphere 0 1 := by
    apply Eventually.frequently
    filter_upwards [hn] with n hn
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℂ) hn
  obtain ⟨A, hA, φ, hφ, hQ⟩ := (isCompact_sphere 0 1).tendsto_subseq' hs
  rw [Metric.mem_sphere, dist_zero_right] at hA
  have hij : ∃ i j, A i j ≠ 0 := by
    by_contra! hzero
    have hz : A = 0 := Matrix.ext hzero
    simp [hz] at hA
  obtain ⟨i, j, hij⟩ := hij
  let L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i).comp A.mulVecLin
  refine ⟨φ, hφ, i, L, ?_, ?_⟩
  · intro hz
    have hz' : A.mulVec (Pi.single j 1) i = 0 :=
      show L (Pi.single j 1) = 0 by rw [hz]; rfl
    rw [Matrix.mulVec_single_one] at hz'
    exact hij hz'
  intro v hv
  have hh : Tendsto (fun n => ‖(Q (φ n)).mulVec v i‖) atTop (𝓝 ‖L v‖) := by
    have hc : Continuous (fun B : Matrix (Fin 4) (Fin 4) ℂ => B.mulVec v i) :=
      (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)
    exact (hc.tendsto A |>.comp hQ).norm
  have hd : Tendsto (fun n => ‖(Q (φ n)).det‖) atTop (𝓝 ‖A.det‖) :=
    (((continuous_id (X := Matrix (Fin 4) (Fin 4) ℂ)).matrix_det.tendsto A).comp hQ).norm
  have hvp : 0 < ‖L v‖ := norm_pos_iff.mpr hv
  refine ⟨(‖L v‖ / 2) ^ 4 / (‖A.det‖ + 1), by positivity, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hn,
    hh.eventually_const_lt (half_lt_self hvp),
    hd.eventually_lt_const (lt_add_one _)] with n hn' hv' hd'
  have he : P (φ n) = (‖P (φ n)‖ : ℂ) • Q (φ n) :=
    (smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hn' : (‖P (φ n)‖ : ℂ) ≠ 0)
      (P (φ n))).symm
  have hbase : (‖L v‖ / 2) ^ 4 / (‖A.det‖ + 1) * ‖(Q (φ n)).det‖ ≤
      ‖(Q (φ n)).mulVec v i‖ ^ 4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hv'.le 4)
    apply le_trans (mul_le_mul_of_nonneg_left hd'.le (by positivity))
    exact (div_mul_cancel₀ _ (by positivity : ‖A.det‖ + 1 ≠ 0)).le
  rw [he, Matrix.det_smul, Matrix.smul_mulVec, Pi.smul_apply, norm_smul,
    Fintype.card_fin, norm_mul, norm_pow, mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hbase (by positivity)

/-- The selected coordinate diverges and achieves the fourth-power estimate. -/
theorem direction_row (P : ℕ → Matrix (Fin 4) (Fin 4) ℂ)
    (h : Tendsto (fun n => ‖(P n).det‖) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (i : Fin 4) (L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ), L ≠ 0 ∧
      ∀ v, L v ≠ 0 →
        Tendsto (fun n => ‖(P (φ n)).mulVec v i‖) atTop atTop ∧
        ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, c * ‖(P (φ n)).det‖ ≤ ‖(P (φ n)).mulVec v i‖ ^ 4 := by
  obtain ⟨φ, hφ, i, L, hL, hbound⟩ := direction_fourth P h
  refine ⟨φ, hφ, i, L, hL, fun v hv => ⟨?_, hbound v hv⟩⟩
  obtain ⟨c, hc, hcv⟩ := hbound v hv
  exact growth_of_fourth (h.comp hφ.tendsto_atTop) (fun _ => norm_nonneg _) hc hcv

/-- Determinant divergence gives a single subsequence and a single exceptional hyperplane. -/
theorem direction (P : ℕ → Matrix (Fin 4) (Fin 4) ℂ)
    (h : Tendsto (fun n => ‖(P n).det‖) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : (Fin 4 → ℂ) →ₗ[ℂ] ℂ, L ≠ 0 ∧
      ∀ v, L v ≠ 0 → Tendsto (fun n => ‖(P (φ n)).mulVec v‖) atTop atTop := by
  obtain ⟨φ, hφ, i, L, hL, hbound⟩ := direction_row P h
  refine ⟨φ, hφ, L, hL, fun v hv => ?_⟩
  exact tendsto_atTop_mono' atTop (Eventually.of_forall fun _ => norm_le_pi_norm _ i)
    (hbound v hv).1

end Repeated
