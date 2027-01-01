module
public import Repeated.RealBase
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section
noncomputable section
namespace Repeated
open MeasureTheory

/-! # Real coordinates for the incident wave

Pairing the two real blocks and rotating each complex coordinate both
preserve the chosen Lebesgue measures. The parameter map is a measurable
equivalence, so preimage volumes agree even for arbitrary sets.
-/

/-- Unit phases give an exact volume parametrization by two real waves. -/
theorem param_volume (d : Wave) (hd : ∀ i, ‖d i‖ = 1) (s : Set Wave) :
    volume s = volume (realParam d ⁻¹' s) := by
  let u (i : Fin 4) : Circle := ⟨d i, mem_sphere_zero_iff_norm.mpr (hd i)⟩
  let e (i : Fin 4) : ℝ × ℝ ≃ᵐ ℂ :=
    Complex.measurableEquivRealProd.symm.trans
      (rotation (u i)).toHomeomorph.toMeasurableEquiv
  have he (i : Fin 4) : MeasurePreserving (e i) :=
    (rotation (u i)).measurePreserving.comp Complex.volume_preserving_equiv_real_prod.symm
  let E : RWave × RWave ≃ᵐ Wave :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 4)).symm.trans
      (MeasurableEquiv.piCongrRight e)
  have hE : MeasurePreserving E :=
    (volume_preserving_pi (f := fun i => ⇑(e i)) he).comp
      (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin 4)).symm
  have h : realParam d = ⇑E := by
    funext z i
    change d i * ((z.1 i : ℂ) + (z.2 i : ℂ)*Complex.I) =
      d i * Complex.measurableEquivRealProd.symm (z.1 i, z.2 i)
    congr 1
    apply Complex.ext <;> simp
  rw [h, hE.measure_preimage_equiv s]

end Repeated
