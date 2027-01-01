module
public import Repeated.Base

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt

/-! # The optical map on a cut

The first factor reconstructs the constrained coordinates (δX, δW, b, p).
The second factor displaces the cut to a level of the logarithmic area
gradient. The two determinants keep track of the orientation of the
observation map.
-/

private def reconstruct (a : Base ℂ) (w : ℂ) : Mat :=
  !![1, 0, 0, 0;
     0, 0, 0, 1;
     -(a.U 2 + a.e*a.U 0)/(2*a.coeff w), -(a.U 3 + a.e*a.U 1)/(2*a.coeff w),
     -(a.U 0 + a.e*a.U 2)/(2*a.coeff w), -(a.U 1 + a.e*a.U 3)/(2*a.coeff w);
     a.e/(w*a.c), 0, 1/(w*a.c), 0]

private def displace (a : Base ℂ) (w : ℂ) : Mat :=
  !![1, 0, 2*a.B 0/rate a, -a.B 0/rate a;
     0, 1, 2*a.B 3/rate a, -a.B 3/rate a;
     0, 0, 1 + 2*a.M/rate a, -a.M/rate a;
     0, 0, 2*(w+a.lam)/rate a, -(w+a.lam)/rate a]

private theorem reconstruct_apply (a : Base ℂ) (w : ℂ) (f : Wave) :
    (reconstruct a w).mulVec f =
      ![f 0, f 3, a.read w f, (f 2 + a.e*f 0)/(w*a.c)] := by
  funext i
  fin_cases i <;>
    simp [reconstruct, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Base.read, dot, J, mix] <;> ring

private theorem factor_apply (a : Base ℂ) (w : ℂ) (f : Wave) :
    (displace a w * reconstruct a w).mulVec f = outputs a w f := by
  rw [← Matrix.mulVec_mulVec, reconstruct_apply]
  funext i
  fin_cases i <;>
    simp [displace, Matrix.mulVec, dotProduct, Fin.sum_univ_four, outputs] <;> ring

private theorem observation_factor (a : Base ℂ) (w : ℂ) :
    observation a w = displace a w * reconstruct a w := by
  ext i j
  have H := factor_apply a w (Pi.single j 1)
  rw [Matrix.mulVec_single_one] at H
  exact congrFun H.symm i

/-- Evaluation of the matrix defined by the four basis responses. -/
theorem observation_apply (a : Base ℂ) (w : ℂ) (f : Fin 4 → ℂ) :
    (observation a w).mulVec f = outputs a w f := by
  rw [observation_factor, factor_apply]

private theorem reconstruct_det (a : Base ℂ) (w : ℂ) :
    (reconstruct a w).det =
      -(a.U 3 + a.e*a.U 1)/(2*a.coeff w) * (1/(w*a.c)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [reconstruct, Matrix.det_fin_three]

private theorem displace_det (a : Base ℂ) (w : ℂ) :
    (displace a w).det = -(w+a.lam)/rate a := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [displace, Matrix.det_fin_three]
  ring

/-- The signed complex determinant in the logarithmic group coordinate. -/
theorem obs_det (a : Base ℂ) (w : ℂ) (hh : a.h = 1) (hc : a.c ≠ 0)
    (hw : w ≠ 0) (hE : w - a.N/2 ≠ 0) (hχ : rate a ≠ 0) :
    (observation a w).det =
      (a.U 3 + a.e*a.U 1) * (w+a.lam) /
        (2*a.c^2*w*(w-a.N/2)*rate a) := by
  have hcoeff : a.coeff w = a.c*(w-a.N/2) := by
    rw [Base.coeff, Base.e, hh]
    ring
  rw [observation_factor, Matrix.det_mul, displace_det, reconstruct_det, hcoeff]
  set E := w - a.N/2
  field_simp

end Repeated
