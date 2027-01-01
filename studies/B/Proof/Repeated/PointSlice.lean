module
public import Repeated.RealBase

@[expose] public section
noncomputable section
namespace Repeated
open MeasureTheory Metric

/-! Real observations split as an affine function of four real incident
coordinates, with bounded remaining coordinates on every fixed input ball. -/

def offsetBlock (P : Mat) (d : Wave) : RMat := Matrix.of fun i j => -(P i j * d j).im

theorem point_param (P : Mat) (d : Wave) (z : RWave × RWave) :
    point P (realParam d z) = (realBlock P d).mulVec z.1 + (offsetBlock P d).mulVec z.2 := by
  funext i
  simp only [point, realParam, realBlock, offsetBlock, Pi.add_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc]
  simp
  ring

theorem snd_le_param (d : Wave) (hd : ∀ i, ‖d i‖ = 1) (z : RWave × RWave) :
    ‖z.2‖ ≤ ‖realParam d z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  refine le_trans ?_ (norm_le_pi_norm (realParam d z) i)
  unfold realParam
  rw [norm_mul,hd,one_mul]
  simpa [Real.norm_eq_abs] using
    (Complex.abs_im_le_norm ((z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I))

theorem point_sublevel (P : Mat) (d : Wave) (hd : ∀ i, ‖d i‖ = 1) (R r : ℝ) :
    realParam d ⁻¹' {v : Wave | ‖v‖ < R ∧ ‖point P v‖ < r} ⊆
      {z : RWave × RWave | ‖z.2‖ < R ∧
        ‖(realBlock P d).mulVec z.1 + (offsetBlock P d).mulVec z.2‖ < r} := by
  intro z hz
  change ‖realParam d z‖ < R ∧ ‖point P (realParam d z)‖ < r at hz
  rw [point_param] at hz
  exact ⟨(snd_le_param d hd z).trans_lt hz.1,hz.2⟩

end Repeated
