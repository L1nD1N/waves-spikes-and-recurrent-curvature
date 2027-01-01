module
public import Repeated.Base

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt

/-! # The cut at fixed orbit area and Q

The spatial displacement is determined by the Q variation because
exp(P) E Q = W. These coordinates require W ≠ 0 only at the cut.
The proof of the determinant does not divide by W + σ Y.
-/

/-- Variations of (P,X,W,μ) at fixed (s,Q), using the lift with l = 0. -/
def relationalOutputs (a : Base ℂ) (w : ℂ) (f : Wave) : Wave :=
  let p := a.pRead w (a.lift w f)
  let q := a.qRead w (a.lift w f) p
  ![p, f 0, f 3, a.read w f] +
    (a.e*q/a.U 3) • ![a.U 0+4, a.B 0, a.B 3, a.M]

def relational (a : Base ℂ) (w : ℂ) : Mat :=
  Matrix.of fun i j => relationalOutputs a w (Pi.single j 1) i

set_option maxHeartbeats 800000 in
theorem relational_apply (a : Base ℂ) (w : ℂ) (f : Wave) :
    (relational a w).mulVec f = relationalOutputs a w f := by
  funext i
  fin_cases i <;>
    simp [relational, relationalOutputs, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Base.pRead, Base.qRead, Base.pData, Base.qData, Base.lift, Base.read,
      dot, mix, J, Pi.single_apply, div_eq_mul_inv, mul_inv_rev] <;> ring

/-- Input coordinates (f_X,p,f_W,f_Y). -/
private def toF (a : Base ℂ) (w : ℂ) : Mat :=
  !![1, 0, 0, 0;
     0, 0, 0, 1;
     -a.e, w*a.c, 0, 0;
     0, 0, 1, 0]

private theorem toF_det (a : Base ℂ) (w : ℂ) : (toF a w).det = w*a.c := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [toF, Matrix.det_fin_three]

/-- The first coordinate column has two nonzero entries. The phase
displacement in these coordinates is (f_W + e f_Y - H p)/q. -/
private def cut (e H P X W M L K T d q : ℂ) : Mat :=
  !![0, 1 - H*P/q, P/q, e*P/q;
     1, -H*X/q, X/q, e*X/q;
     0, -H*W/q, 1+W/q, e*W/q;
     -L/d, -K/d-H*M/q, -T/d+M/q, -H/d+e*M/q]

set_option maxHeartbeats 600000 in
private theorem cut_det (e H P X W M L K T d q : ℂ) (hd : d ≠ 0) (hq : q ≠ 0) :
    (cut e H P X W M L K T d q).det =
      (H*(q+W-H*P) - e*(L*X+K*P+T*W+d*M))/(d*q) := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp [cut, Matrix.det_fin_three,
    show (3 : Fin 4).succAbove 1 = 1 by rfl, show (3 : Fin 4).succAbove 2 = 2 by rfl,
    show (1 : Fin 4).succAbove 1 = 2 by rfl, show (1 : Fin 4).succAbove 2 = 3 by rfl]
  field_simp
  ring

private def cutAt (a : Base ℂ) (w : ℂ) : Mat :=
  cut a.e (a.U 3+a.e*a.U 1) (a.U 0+4) (a.B 0) (a.B 3) a.M
    ((1-a.e^2)*a.U 2) ((a.U 0+a.e*a.U 2)*(w*a.c)) (a.U 1+a.e*a.U 3)
    (2*a.coeff w) ((w+3)*a.U 3)

private theorem convert_apply (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (hc : a.c ≠ 0) (hw : w ≠ 0) (v : Wave) :
    (relational a w * toF a w).mulVec v = (cutAt a w).mulVec v := by
  rw [← Matrix.mulVec_mulVec, relational_apply]
  have hp : a.pRead w (a.lift w ((toF a w).mulVec v)) = v 1 := by
    simp [Base.pRead, Base.lift, Base.pData, toF, dotProduct, Fin.sum_univ_four]
    field_simp
  have hq : a.e * a.qRead w (a.lift w ((toF a w).mulVec v)) (v 1) / a.U 3 =
      (v 2 + a.e*v 3 - (a.U 3+a.e*a.U 1)*v 1)/((w+3)*a.U 3) := by
    simp [Base.qRead, Base.lift, Base.qData, toF, dotProduct, Fin.sum_univ_four,
      Base.e, hh]
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp
  unfold relationalOutputs
  simp only [hp, hq]
  funext i
  fin_cases i <;> simp [cutAt, cut, toF, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    Base.read, dot, mix, J] <;> ring

private theorem convert (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (hc : a.c ≠ 0) (hw : w ≠ 0) :
    relational a w * toF a w = cutAt a w := by
  ext i j
  have H := convert_apply a w hh hc hw (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at H
  exact congrFun H i

/-- Contract the mixed rate against JU using the background momentum identity. -/
private theorem correction (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (he : 1 - a.e^2 ≠ 0) (hcon : a.constraint = 0)
    (hz : a.U 2 + a.e*(a.U 0+4) = 0) :
    (1-a.e^2)*a.U 2*a.B 0 + (a.U 0+a.e*a.U 2)*(w*a.c)*(a.U 0+4) +
      (a.U 1+a.e*a.U 3)*a.B 3 + 2*a.coeff w*a.M =
    a.e*(w+a.lam)*(2*a.M+(a.U 0+a.e*a.U 2)*(a.U 0+4)) -
      (a.U 3+a.e*a.U 1)*a.B 1 := by
  have hu : dot a.U (J a.U) = 4*a.e*a.M := by
    unfold Base.constraint at hcon
    linear_combination 4*hcon
  have hB := flux a.U a.N
  rw [← a.mix_B he, hu] at hB
  have hZ := congrFun (a.mix_B he) 2
  simp [dot, mix, J] at hB
  simp [mix, J, F] at hZ
  have ht : a.c = a.e := by rw [Base.e, hh, one_mul]
  rw [Base.coeff, ht, Base.lam]
  linear_combination hB - (a.U 0+a.e*a.U 2)*hZ -
    (a.U 0+a.e*a.U 2)*(a.N/2-1)*hz

private theorem numerator (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (he : 1 - a.e^2 ≠ 0) (hcon : a.constraint = 0)
    (hz : a.U 2 + a.e*(a.U 0+4) = 0) :
    (a.U 3+a.e*a.U 1)*((w+3)*a.U 3 + a.B 3 - (a.U 3+a.e*a.U 1)*(a.U 0+4)) -
      a.e*((1-a.e^2)*a.U 2*a.B 0 + (a.U 0+a.e*a.U 2)*(w*a.c)*(a.U 0+4) +
        (a.U 1+a.e*a.U 3)*a.B 3 + 2*a.coeff w*a.M) =
      (a.U 3^2+a.e^2*a.U 2^2)*(w+a.lam) := by
  rw [correction a w hh he hcon hz]
  have hW : a.B 3+a.e*a.B 1-(a.U 3+a.e*a.U 1)*(a.U 0+4) = (a.lam-3)*a.U 3 := by
    have H := congrFun (a.mix_B he) 3
    simp [mix, J, F] at H
    unfold Base.lam
    linear_combination H - a.U 1*hz
  have hμ : a.e*(2*a.M+(a.U 0+a.e*a.U 2)*(a.U 0+4)) =
      a.U 1*a.U 3-a.e*a.U 2^2 := by
    simp [Base.constraint, dot, J] at hcon
    linear_combination -2*hcon + (a.U 0+a.e*a.U 2)*hz
  linear_combination (a.U 3+a.e*a.U 1)*hW - a.e*(w+a.lam)*hμ

/-- Exact signed determinant of the relational cut. The frequency dependence
is a single factor common to all cuts up to the ratio of the two gauge
denominators. The pivot W + e Y is unrestricted. -/
theorem relational_det (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (hc : a.c ≠ 0) (he : 1 - a.e^2 ≠ 0) (hw : w ≠ 0)
    (hE : w - a.N/2 ≠ 0) (hq : w + 3 ≠ 0) (hW : a.U 3 ≠ 0)
    (hcon : a.constraint = 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0) :
    (relational a w).det =
      (a.U 3^2+a.e^2*a.U 2^2)*(w+a.lam) /
        (2*a.c^2*w*(w-a.N/2)*(w+3)*a.U 3) := by
  have hcoeff : a.coeff w = a.c*(w-a.N/2) := by
    rw [Base.coeff, Base.e, hh]
    ring
  have hd : 2*a.coeff w ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hc hE)
  have H := congrArg Matrix.det (convert a w hh hc hw)
  rw [Matrix.det_mul, toF_det, cutAt,
    cut_det _ _ _ _ _ _ _ _ _ _ _ hd (mul_ne_zero hq hW),
    numerator a w hh he hcon hz, hcoeff] at H
  rw [← eq_div_iff (mul_ne_zero hw hc)] at H
  rw [H]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end Repeated
