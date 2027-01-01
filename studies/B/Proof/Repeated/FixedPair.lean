module
public import Repeated.Readout
public import Repeated.Regular

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt

/-! # The cut at fixed (s,Q) in an arbitrary lift

Fixing Q displaces the observation point by a quantity computed from
exp(P) δQ. Its change under a spatial pullback cancels the changes
of the four fields at the undisplaced point.
-/

def pairReadout (a : Base ℂ) (w : ℂ) (m : Mode ℂ) : Wave :=
  let p := a.pRead w m
  let q := a.qRead w m p
  ![p, m.1 0, m.1 3, m.2.1] +
    (a.e*q/a.U 3) • ![a.U 0+4, a.B 0, a.B 3, a.M]

/-- The spatial displacement increases by the relabeling coefficient. -/
theorem pairShift_relabel (a : Base ℂ) (w : ℂ) (hh : a.h = 1) (hc : a.c ≠ 0)
    (hw : w ≠ 0) (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hW : a.U 3 ≠ 0) (hq : w + 3 ≠ 0) (m : Mode ℂ) (r : ℂ) :
    let n := m - r • a.line w
    a.e * a.qRead w n (a.pRead w n) / a.U 3 =
      a.e * a.qRead w m (a.pRead w m) / a.U 3 + r := by
  have hl : a.qData (a.line w) (a.U 0+4) = -(w+3)*a.U 3 := by
    have H := congrFun (a.mix_B he) 3
    simp [mix, J, F] at H
    simp only [Base.qData, Base.line, Base.denom, Base.lam, hh, one_smul, one_mul]
    linear_combination H - a.U 1*hz
  have hsub : a.qData (m - r • a.line w) (a.pRead w (m - r • a.line w)) =
      a.qData m (a.pRead w m) - r*a.qData (a.line w) (a.U 0+4) := by
    rw [primitive_relabel a w hh hc hw he hz]
    simp only [Base.qData, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Base.qRead, hsub, hl]
  rw [show a.e = a.c by rw [Base.e, hh, one_mul], hh, mul_one]
  field_simp
  ring

/-- All four fixed-pair measurements are insensitive to the spatial gauge. -/
theorem pairReadout_relabel (a : Base ℂ) (w : ℂ) (hh : a.h = 1) (hc : a.c ≠ 0)
    (hw : w ≠ 0) (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hW : a.U 3 ≠ 0) (hq : w + 3 ≠ 0) (m : Mode ℂ) (r : ℂ) :
    pairReadout a w (m - r • a.line w) = pairReadout a w m := by
  unfold pairReadout
  dsimp only
  rw [pairShift_relabel a w hh hc hw he hz hW hq, primitive_relabel a w hh hc hw he hz]
  funext i
  fin_cases i <;> simp [Base.line, hh] <;> ring

/-- A constrained lift produces exactly the relational output of its quotient. -/
theorem pairReadout_eq (a : Base ℂ) (w : ℂ) (hh : a.h = 1) (hc : a.c ≠ 0)
    (hw : w ≠ 0) (he : 1 - a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (hW : a.U 3 ≠ 0) (hC : a.constraint = 0) (hd : a.denom w ≠ 0)
    (hD : a.coeff w ≠ 0) (hq : w + 3 ≠ 0) (m : Mode ℂ) (hm : a.lin w m = 0) :
    pairReadout a w m = relationalOutputs a w (a.f w m) := by
  rw [← pairReadout_relabel a w hh hc hw he hz hW hq m (m.2.2/a.denom w),
    ← Base.remove, a.remove_lift w he hC hd hD hm]
  rfl

end Repeated
