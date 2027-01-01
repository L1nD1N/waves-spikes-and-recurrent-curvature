module
public import Bianchi32.VolumeFlowDet
public import Bianchi32.JacFlow

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory VolumeFlow
open scoped ENNReal

theorem flow_diff : Diff := fun t => (contDiff_flow t).differentiable one_ne_zero

theorem μ_flow (t : ℝ) {A : Set Vec} (hA : MeasurableSet A) (ha : A ⊆ positiveData) :
    μ (flow t '' A) = ∫⁻ y in A, ENNReal.ofReal (Real.exp (2*Sclock y t)) ∂μ :=
  measure_formula flow_diff Variation.derivative_zero t hA ha

theorem μ_lower {M : ℝ} (t : ℝ) {A : Set Vec} (hA : MeasurableSet A)
    (ha : A ⊆ positiveData) (h : ∀ y ∈ A, M ≤ Real.exp (2*Sclock y t)) :
    ENNReal.ofReal M * μ A ≤ μ (flow t '' A) := by
  rw [μ_flow t hA ha,←setLIntegral_const]
  exact setLIntegral_mono' hA (fun x hx => ENNReal.ofReal_le_ofReal (h x hx))

theorem μ_upper {M : ℝ} (hM : 0 < M) (t : ℝ) {A : Set Vec} (hA : MeasurableSet A)
    (ha : A ⊆ positiveData) (h : ∀ y ∈ A, M ≤ Real.exp (2*Sclock y t)) :
    μ A ≤ ENNReal.ofReal M⁻¹ * μ (flow t '' A) := by
  have H := mul_le_mul_right (μ_lower t hA ha h) (ENNReal.ofReal M⁻¹)
  rwa [←mul_assoc,←ENNReal.ofReal_mul (inv_pos.mpr hM).le,inv_mul_cancel₀ hM.ne',
    ENNReal.ofReal_one,one_mul] at H

end Bianchi32
