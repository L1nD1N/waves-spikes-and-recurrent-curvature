module
public import Repeated.Minor
public import Repeated.Param
public import Repeated.PointSlice
public import Repeated.Slab
public import Repeated.PointTypical
public import Repeated.PointGrowth

@[expose] public section
noncomputable section
namespace Repeated
open MeasureTheory Metric Filter
open scoped ENNReal

/-! A single real point sample loses four dimensions. An incident ball
bounds the four remaining coordinates uniformly in the chosen minor. -/

theorem point_volume (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ P : Mat, 0 < ‖P.det‖ → ∀ r : ℝ, 0 < r →
      volume {v : Wave | ‖v‖ < R ∧ ‖point P v‖ < r} ≤
        ENNReal.ofReal ((‖P.det‖)⁻¹ * r ^ 4) * C := by
  refine ⟨ENNReal.ofReal 16 * volume (ball (0 : RWave) 1) * volume (ball (0 : RWave) R),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_ne_top)
      measure_ball_ne_top, ?_⟩
  intro P hp r hr
  obtain ⟨d,hd,h⟩ := large_minor P
  have ha : 0 < |(realBlock P d).det| := by linarith
  have hc : Continuous (offsetBlock P d).mulVec :=
    (offsetBlock P d).toLin'.continuous_of_finiteDimensional
  rw [param_volume d hd]
  refine le_trans (measure_mono (point_sublevel P d hd R r)) ?_
  refine le_trans (slab_volume (realBlock P d) _ hc (abs_pos.mp ha) hr) ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have h' : |(realBlock P d).det|⁻¹ ≤ ‖P.det‖⁻¹ * 16 := by
    rw [inv_eq_one_div, inv_mul_eq_div]
    exact (div_le_div_iff₀ ha hp).mpr (by simpa using h)
  exact (mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ r^4)).trans_eq (by ring)

theorem Expands.real_point {x : Data} {T : ℕ → ℝ} {q : BianchiZero.State} {P : ℕ → Mat}
    (h : Expands x T P) (r : Returns x T q) :
    ∀ᵐ v : Wave ∂volume, PointGrows T (fun j => ‖point (P j) v‖) := by
  have hp := (h.lower r).1.mono fun _ he => (Real.exp_pos _).trans_le he
  have hs := ae_point_fourth hp (fun R => by
    obtain ⟨C,hC,hb⟩ := point_volume R
    exact ⟨C,hC,fun n => hb (P n)⟩)
  filter_upwards [hs] with v hv
  exact point_growth h r (fun _ => norm_nonneg _) hv

end Repeated
