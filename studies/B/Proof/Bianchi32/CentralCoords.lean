module
public import Bianchi32.CentralPolar

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! For a timelike position and its forward direction we use the
opposite null endpoint in homogeneous coordinates. This eliminates
division from the open chart conditions. -/

def rear (Y P : W) := minus (mulW (2*J Y P) Y) (mulW (gram Y Y) P)
def coeff (Y P : W) := height (rear Y P) / (2*J Y P)
def loc (c : Center) := Transport.line (c 0) (c 1) (c 2) (c 3)

structure Regular (c : Center) (Y P : W) : Prop where
  supp : 0 < J Y P
  ht : 0 < height (rear Y P)
  fwd : 0 < dot (c 0) P
  bwd : 0 < dot (c 1) (rear Y P)

variable {E : Set ℝ} {Y P : W} {p q l h : ℝ} {c : Center}

theorem rear_null (Y : W) (hp : unit P) : gram (rear Y P) (rear Y P) = 0 := by
  rw [rear, gram_minus_left, gram_minus_right, gram_minus_right,
    gram_mulW_left,gram_mulW_left,gram_mulW_left,gram_mulW_left,
    gram_mulW_right,gram_mulW_right,gram_mulW_right,gram_mulW_right,
    hp.2,gram_symm P Y,J]
  ring

theorem rear_height (Y : W) (hp : unit P) :
    height (rear Y P) = 2*J Y P * height Y - gram Y Y := by
  rw [rear,height_minus,height_mulW,height_mulW,hp.1,mul_one]

theorem loc_inner (hc : Good E c) : 0 < gram (wave (c 1)) (wave (c 0)) := by
  obtain ⟨_,hl,hh,hm,hu,hv⟩ := hc
  have hg := chamber_timelike _ hm.le hu hv.le
  rw [line_square] at hg
  exact pos_of_mul_pos_right
    (pos_of_mul_pos_right hg (mul_nonneg (by norm_num) (sub_nonneg.mpr hh.le))) hl.le

theorem loc_supp (hc : Good E c) : 0 < J (loc c) (wave (c 0)) := by
  rw [loc,J_line]
  exact mul_pos hc.2.1 (loc_inner hc)

theorem rear_loc (c : Center) :
    rear (loc c) (wave (c 0)) =
      mulW (2*J (loc c) (wave (c 0))*c 2) (wave (c 1)) := by
  rw [rear,loc,J_line,line_square]
  simp only [Transport.line,mulW,minus,joint,W.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem coeff_loc (hc : Good E c) : coeff (loc c) (wave (c 0)) = c 2 := by
  rw [coeff,rear_loc,height_mulW,Occ.wave_height,mul_one]
  have := loc_supp hc
  field_simp

theorem regular_loc (hc : Good E c) : Regular c (loc c) (wave (c 0)) := by
  have hj := loc_supp hc
  have hl := hc.2.1
  refine ⟨hj,?_,by rw [dot_wave]; norm_num,?_⟩
  · rw [rear_loc,height_mulW,Occ.wave_height]
    positivity
  · rw [rear_loc,dot_mulW,dot_wave]
    positivity

theorem Regular.pos (hr : Regular c Y P) : 0 < coeff Y P :=
  div_pos hr.ht (mul_pos (by norm_num) hr.supp)

theorem regular_repr (hr : Regular c Y P) (hp : unit P) :
    Transport.line (turn (c 0) P) (turn (c 1) (rear Y P)) (coeff Y P) (height Y) = Y := by
  have hr' := polar_repr (rear_null Y hp) hr.ht hr.bwd
  have h₁ : mulW (coeff Y P) (wave (turn (c 1) (rear Y P))) =
      mulW (2*J Y P)⁻¹ (rear Y P) := by
    have H (a b : ℝ) (U : W) : mulW (a/b) U = mulW b⁻¹ (mulW a U) := by
      simp only [mulW,W.mk.injEq]
      exact ⟨by ring,by ring,by ring⟩
    rw [coeff,H,hr']
  rw [Transport.line,polar_unit hp hr.fwd,h₁,coeff,rear_height Y hp,rear]
  refine Eq.trans ?_ (show W.mk Y.m Y.u Y.v = Y from rfl)
  have := hr.supp
  simp only [joint,mulW,minus,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem ray_iff {d : Data} {T : ℝ} (hw : Free.Above 10 (walls (orbit d.val 0)))
    (hw' : walls (orbit d.val 0) = mulW T (Transport.line p q l h))
    (hu : Free.unitVel (orbit d.val 0) = wave p) : RayAt d T p q l h := by
  let z := orbit d.val 0
  have hs : Sector z := Free.sector d 0
  have hr := Free.radii (by norm_num : (9:ℝ) ≤ 10) hs hw
  have hr' : 0 < Free.rad z := hr.rad_pos
  have hn : z 3 ≠ 0 := by
    intro hz
    have hc : 0 < Free.chi z := hr.chi_pos
    rw [Free.chi_eq hs, hh, hz,zero_div,abs_zero] at hc
    exact lt_irrefl _ hc
  refine ⟨hw',hn,Free.rad z,hr',?_,?_⟩
  all_goals
    change Free.unitVel z = _ at hu
    rw [Free.unitVel_signed hs hr,wave] at hu
    have hx := congrArg X hu
    have hz := congrArg Z hu
    rw [(ray_components _ _).2.1,(ray_components _ _).2.1,div_eq_iff hr'.ne'] at hx
    rw [(ray_components _ _).2.2.1,(ray_components _ _).2.2.1,div_eq_iff hr'.ne'] at hz
  · change zz z = _
    linarith only [hx,hz]
  · change Free.signedS z = _
    linarith only [hx]

end Bianchi32.Central.Final
