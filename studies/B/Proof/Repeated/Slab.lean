module
public import Repeated.RealBase
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace Repeated
open MeasureTheory Metric

/-- On each fixed second coordinate the offset only changes the center
of the target ball. The four-dimensional Jacobian is common to all slices. -/
theorem slab_volume (A : RMat) (B : RWave → RWave) (hB : Continuous B)
    (hA : A.det ≠ 0) {R r : ℝ} (hr : 0 < r) :
    volume {z : RWave × RWave | ‖z.2‖ < R ∧ ‖A.mulVec z.1 + B z.2‖ < r} ≤
      ENNReal.ofReal ((|A.det|)⁻¹ * r ^ 4) * volume (ball (0 : RWave) 1) *
        volume (ball (0 : RWave) R) := by
  let S := {z : RWave × RWave | ‖z.2‖ < R ∧ ‖A.mulVec z.1 + B z.2‖ < r}
  have hs : MeasurableSet S := by
    have hm : Continuous fun z : RWave × RWave => A.mulVec z.1 :=
      A.toLin'.continuous_of_finiteDimensional.comp continuous_fst
    exact (isOpen_lt continuous_snd.norm continuous_const).measurableSet.inter
      (isOpen_lt (hm.add (hB.comp continuous_snd)).norm continuous_const).measurableSet
  have hd : A.toLin'.det ≠ 0 := by rwa [LinearMap.det_toLin']
  have hdim : Module.finrank ℝ RWave = 4 := by
    simp [RWave]
  change volume S ≤ _
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hs]
  refine le_trans ?_ (lintegral_indicator_const_le _ _)
  apply lintegral_mono
  intro y
  change volume ((fun x : RWave => (x,y)) ⁻¹' S) ≤ _
  by_cases hy : y ∈ ball (0 : RWave) R
  · rw [Set.indicator_of_mem hy]
    have hn : ‖y‖ < R := by simpa [mem_ball] using hy
    have he : (fun x : RWave => (x,y)) ⁻¹' S = A.toLin' ⁻¹' ball (-B y) r := by
      ext x
      simp [S, hn, mem_ball, dist_eq_norm, sub_neg_eq_add, Matrix.toLin'_apply]
    rw [he, Measure.addHaar_preimage_linearMap volume hd,
      Measure.addHaar_ball_of_pos volume (-B y) hr, hdim, LinearMap.det_toLin',
      abs_inv, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
  · have hn : ¬ ‖y‖ < R := by simpa [mem_ball] using hy
    have he : (fun x : RWave => (x,y)) ⁻¹' S = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hn h.1
    rw [he, measure_empty]
    exact zero_le

end Repeated
