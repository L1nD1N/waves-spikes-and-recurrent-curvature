module
public import Repeated.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Repeated
open Filter MeasureTheory Metric
open scoped ENNReal Real Topology

/-! The complex determinant squares under restriction to real scalars.
The exceptional volumes are summable, without any condition on the
singular vectors or on the initial finitely many matrices. -/

theorem volume_preimage (P : Mat) (hp : 0 < ‖P.det‖) {r : ℝ} (hr : 0 < r) :
    volume {v : Wave | ‖P.mulVec v‖ < r} =
      ENNReal.ofReal ((‖P.det‖ ^ 2)⁻¹ * r ^ 8) * volume (ball (0 : Wave) 1) := by
  let A : Wave →ₗ[ℝ] Wave := P.toLin'.restrictScalars ℝ
  have hd : A.det = ‖P.det‖ ^ 2 := by
    rw [show A = P.toLin'.restrictScalars ℝ from rfl, LinearMap.det_restrictScalars,
      LinearMap.det_toLin', Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hA : A.det ≠ 0 := hd ▸ (pow_ne_zero 2 hp.ne')
  have hs : {v : Wave | ‖P.mulVec v‖ < r} = A ⁻¹' ball 0 r := by
    ext v
    simp [A, mem_ball, Matrix.toLin'_apply]
  have hdim : Module.finrank ℝ Wave = 8 := by
    simp [Wave, Module.finrank_pi_fintype, Complex.finrank_real_complex]
  rw [hs, Measure.addHaar_preimage_linearMap volume hA,
    Measure.addHaar_ball_of_pos volume (0 : Wave) hr, hd, hdim,
    abs_of_pos (inv_pos.mpr (pow_pos hp _)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_pos.mpr (pow_pos hp _)).le]

private theorem ratio_le {x ε : ℝ} {n : ℕ} (hε : 0 < ε) (hx : Real.exp n ≤ x) :
    (x ^ 2)⁻¹ * (x ^ ((1 : ℝ) / 4 - ε)) ^ 8 ≤ Real.exp (-(8 * ε)) ^ n := by
  have hx' := (Real.exp_pos _).trans_le hx
  have hn : (n : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx').mpr hx
  rw [Real.rpow_def_of_pos hx', ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  calc
    _ = Real.exp (Real.log x * (-(8 * ε))) := by
      conv_lhs => lhs; arg 1; lhs; rw [← Real.exp_log hx']
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hn (by linarith))

variable {P : ℕ → Mat}

/-- A fixed determinant exponent below one fourth holds eventually for
almost every complex input, measured with eight-dimensional volume. -/
theorem ae_eventually_det_pow (hP : ∀ᶠ n : ℕ in atTop, Real.exp n ≤ ‖(P n).det‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ v : Wave ∂volume, ∀ᶠ n in atTop,
      ‖(P n).det‖ ^ ((1 : ℝ) / 4 - ε) ≤ ‖(P n).mulVec v‖ := by
  let bad (n : ℕ) := {v : Wave | Real.exp n ≤ ‖(P n).det‖ ∧
    ‖(P n).mulVec v‖ < ‖(P n).det‖ ^ ((1 : ℝ) / 4 - ε)}
  let q := ENNReal.ofReal (Real.exp (-(8 * ε)))
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hb (n : ℕ) : volume (bad n) ≤ q ^ n * volume (ball (0 : Wave) 1) := by
    by_cases hn : Real.exp n ≤ ‖(P n).det‖
    · have hp := (Real.exp_pos _).trans_le hn
      simp only [bad, hn, true_and]
      rw [volume_preimage _ hp (Real.rpow_pos_of_pos hp _)]
      refine mul_le_mul_left ?_ _
      rw [show q = ENNReal.ofReal (Real.exp (-(8 * ε))) from rfl,
        ← ENNReal.ofReal_pow (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (ratio_le hε hn)
    · simp [bad, hn]
  have hsum : ∑' n, volume (bad n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_geometric_lt_top.mpr hq).ne measure_ball_ne_top
  filter_upwards [ae_eventually_notMem hsum] with v hv
  filter_upwards [hv,hP] with n hn h
  exact le_of_not_gt fun hlt => hn ⟨h,hlt⟩

/-- The exceptional null set can be chosen independently of the exponent. -/
theorem ae_all_det_pow (hP : ∀ᶠ n : ℕ in atTop, Real.exp n ≤ ‖(P n).det‖) :
    ∀ᵐ v : Wave ∂volume, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖(P n).det‖ ^ ((1 : ℝ) / 4 - ε) ≤ ‖(P n).mulVec v‖ := by
  have hall (j : ℕ) := ae_eventually_det_pow hP (by positivity : 0 < 1 / ((j : ℝ) + 1))
  filter_upwards [ae_all_iff.mpr hall] with v hv
  intro ε hε
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [hv j, hP] with n hn h
  have h1 := (Real.one_le_exp (Nat.cast_nonneg n)).trans h
  exact (Real.rpow_le_rpow_of_exponent_le h1
    (sub_le_sub_left hj.le ((1 : ℝ) / 4))).trans hn

theorem ae_tendsto_mulVec (hP : ∀ᶠ n : ℕ in atTop, Real.exp n ≤ ‖(P n).det‖) :
    ∀ᵐ v : Wave ∂volume, Tendsto (fun n => ‖(P n).mulVec v‖) atTop atTop := by
  filter_upwards [ae_eventually_det_pow hP (by norm_num : (0 : ℝ) < 1 / 8)] with v hv
  have ht : Tendsto (fun n : ℕ => Real.exp ((n : ℝ) * (1/8))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 8))
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hv,hP] with n hn h
  refine le_trans ?_ hn
  rw [Real.rpow_def_of_pos ((Real.exp_pos _).trans_le h), Real.exp_le_exp]
  have hlog := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h
  linarith

end Repeated
