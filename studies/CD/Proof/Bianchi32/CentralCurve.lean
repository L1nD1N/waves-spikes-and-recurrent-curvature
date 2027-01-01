module
public import Bianchi32.CentralOpen
public import Bianchi32.QuantNormalize

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! Smooth line coordinates of an actual one-parameter family of states. -/

def Y (T : ℝ) (d : Data) := mulW T⁻¹ (walls (orbit d.val 0))
def P (d : Data) := Free.unitVel (orbit d.val 0)
def view (T : ℝ) (d : Data) : Pair3 := (pack (Y T d), pack (P d))
def forward (c : Center) (f : ℝ → Data) (x : ℝ) := turn (c 0) (P (f x))
def backward (c : Center) (T : ℝ) (f : ℝ → Data) (x : ℝ) :=
  turn (c 1) (rear (Y T (f x)) (P (f x)))
def lam (T : ℝ) (f : ℝ → Data) (x : ℝ) := coeff (Y T (f x)) (P (f x))

variable {T x : ℝ} {d : Data} {c : Center} {f : ℝ → Data} {E : Set ℝ}

theorem Y_eq (hT : 0 < T) (hr : RayAt d T (c 0) (c 1) (c 2) (c 3)) :
    Y T d = loc c := by
  rw [Y,hr.1,loc]
  simp only [mulW,←mul_assoc,inv_mul_cancel₀ hT.ne',one_mul]

theorem P_eq (hw : Free.Above 10 (walls (orbit d.val 0)))
    (hr : RayAt d T (c 0) (c 1) (c 2) (c 3)) :
    P d = wave (c 0) := Free.unitVel_wave le_rfl hw hr

theorem height_eq (hr : RayAt d T (c 0) (c 1) (c 2) (c 3)) :
    height (walls (orbit d.val 0)) = T * c 3 := by
  rw [hr.1,height_mulW,Transport.line,height_joint,height_mulW,
    Occ.wave_height,Occ.wave_height]
  ring

theorem center (hT : 0 < T) (hc : Good E c) (hw : Free.Above 10 (walls (orbit (f x).val 0)))
    (hr : RayAt (f x) T (c 0) (c 1) (c 2) (c 3)) :
    forward c f x = c 0 ∧ backward c T f x = c 1 ∧ lam T f x = c 2 := by
  simp only [forward,backward,lam,Y_eq (c := c) hT hr,P_eq (c := c) hw hr,
    coeff_loc hc,rear_loc,turn_wave,turn_scaled,and_self]

structure Inside (c : Center) (T : ℝ) (d : Data) : Prop where
  clear : Free.Above 10 (walls (orbit d.val 0))
  level : height (walls (orbit d.val 0)) = T * c 3
  regular : Regular c (Y T d) (P d)

theorem Inside.unit (h : Inside c T (f x)) : P (f x) = wave (forward c f x) :=
  (polar_unit (Free.unitVel_unit le_rfl (Free.sector _ _) h.clear) h.regular.fwd).symm

theorem Inside.ray (h : Inside c T (f x)) (hT : 0 < T) :
    RayAt (f x) T (forward c f x) (backward c T f x) (lam T f x) (c 3) := by
  have hp : Co.unit (P (f x)) := Free.unitVel_unit le_rfl (Free.sector _ _) h.clear
  have hh : height (Y T (f x)) = c 3 := by
    rw [Y,height_mulW,h.level,inv_mul_cancel_left₀ hT.ne']
  refine ray_iff h.clear ?_ h.unit
  rw [forward,backward,lam,←hh,regular_repr h.regular hp,Y]
  simp only [mulW,←mul_assoc,mul_inv_cancel₀ hT.ne',one_mul]

theorem view_smooth (T : ℝ) (hf : Smooth f x) (hw : Free.Above 10 (walls (orbit (f x).val 0))) :
    ContDiffAt ℝ 1 (fun z => view T (f z)) x := by
  apply ContDiffAt.prodMk
  · apply contDiffAt_pi.mpr
    have hh (i : Wall) : ContDiffAt ℝ 1 (fun y => T⁻¹ * Free.position f 0 i y) x :=
      contDiffAt_const.mul (Free.position_smooth hf (τ := 0) contDiffAt_const i)
    intro i
    fin_cases i
    · exact hh .frame1
    · exact hh .frame3
    · exact hh .curvature
  · apply contDiffAt_pi.mpr
    have hh := Free.unitVelocity_smooth le_rfl hf hw
    intro i
    fin_cases i
    · exact hh .frame1
    · exact hh .frame3
    · exact hh .curvature

theorem turn_smooth {z : ℝ → Triple} (hz : ContDiffAt ℝ 1 z x) {p : ℝ}
    (hd : 0 < dot p (get (z x))) : ContDiffAt ℝ 1 (fun y => turn p (get (z y))) x := by
  have ha : ContDiffAt ℝ 1 (fun y => (p,z y)) x := contDiffAt_const.prodMk hz
  have hb : ContDiffAt ℝ 1 (fun y => cross p (get (z y))) x :=
    sinAngle_smooth.contDiffAt.comp (f := fun y => (p,z y)) x ha
  have hc : ContDiffAt ℝ 1 (fun y => dot p (get (z y))) x :=
    cosAngle_smooth.contDiffAt.comp (f := fun y => (p,z y)) x ha
  exact contDiffAt_const.add (Real.contDiff_arctan.contDiffAt.comp
    (f := fun y => cross p (get (z y)) / dot p (get (z y))) x (hb.div hc hd.ne'))

theorem Inside.smooth (h : Inside c T (f x)) (hf : Smooth f x) :
    ContDiffAt ℝ 1 (forward c f) x ∧ ContDiffAt ℝ 1 (backward c T f) x ∧
      ContDiffAt ℝ 1 (lam T f) x := by
  have hv := view_smooth T hf h.clear
  have hb : ContDiffAt ℝ 1 (fun y => backVec (view T (f y))) x :=
    backVec_smooth.contDiffAt.comp x hv
  refine ⟨turn_smooth (p := c 0) hv.snd h.regular.fwd,
    turn_smooth (p := c 1) hb h.regular.bwd,?_⟩
  have hj : ContDiffAt ℝ 1 (fun y => J (Y T (f y)) (P (f y))) x :=
    supp_smooth.contDiffAt.comp x hv
  have hh : ContDiffAt ℝ 1 (fun y => height (rear (Y T (f y)) (P (f y)))) x :=
    size_smooth.contDiffAt.comp x hb
  exact hh.div (contDiffAt_const.mul hj) (mul_ne_zero (by norm_num) h.regular.supp.ne')

theorem Inside.normalized (h : Inside c T d) (hT : 0 < T) :
    0 < gram (Y T d) (Y T d) := by
  have hh (i : Wall) : 0 < coord i (Y T d) := by
    rw [Y,coord_scale]
    exact mul_pos (inv_pos.mpr hT) (lt_of_lt_of_le (by norm_num) (h.clear i))
  exact chamber_timelike _ (hh .frame1).le (hh .frame3) (hh .curvature).le

theorem Inside.upper (h : Inside c T (f x)) (hT : 0 < T) : lam T f x < c 3 := by
  have hp : Co.unit (P (f x)) := Free.unitVel_unit le_rfl (Free.sector _ _) h.clear
  have hh : height (Y T (f x)) = c 3 := by
    rw [Y,height_mulW,h.level,inv_mul_cancel_left₀ hT.ne']
  rw [lam,coeff,rear_height _ hp,hh,div_lt_iff₀ (mul_pos (by norm_num) h.regular.supp)]
  linarith only [h.normalized hT]

theorem Inside.inner (h : Inside c T (f x)) (hT : 0 < T) :
    0 < gram (wave (backward c T f x)) (wave (forward c f x)) := by
  have hu : Y T (f x) =
      Transport.line (forward c f x) (backward c T f x) (lam T f x) (c 3) := by
    rw [Y,(h.ray hT).1]
    simp only [mulW,←mul_assoc,inv_mul_cancel₀ hT.ne',one_mul]
  have hj := h.regular.supp
  rw [hu,h.unit,J_line] at hj
  exact pos_of_mul_pos_right hj h.regular.pos.le

theorem j_scale (hT : 0 < T) (f : ℝ → Data) (x : ℝ) :
    (jet f x).j = T * J (Y T (f x)) (P (f x)) := by
  rw [Y,J,gram_mulW_left,mul_inv_cancel_left₀ hT.ne']
  rfl

end Bianchi32.Central.Final
