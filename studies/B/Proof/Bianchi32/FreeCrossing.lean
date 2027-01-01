module
public import Bianchi32.FreeSection

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! A transverse arrival on either an incoming wall or a height section.
Every hypothesis is an inequality on initial data and the affine prediction. -/

variable {a : Face} {d e : Data} {L M B c s t : ℝ}

structure Window (d : Data) (a : Face) (c L M B : ℝ) : Prop where
  level : 0 ≤ L
  horizon : 0 ≤ M
  inv : 1 ≤ B
  small : 4*B*rapid L M ≤ 1
  transverse : 1 ≤ B * a.slope d
  start : Above (L+1) (walls (orbit d.val 0))
  stop : Above (L+1) (prediction d M)
  before : a.level d 0 < c
  after : c + 2*rapid L M < a.normal (prediction d M)

namespace Window

variable (w : Window d a c L M B)
include w

theorem inv_pos : 0 < B := lt_of_lt_of_le zero_lt_one w.inv

theorem error_small : rapid L M ≤ 1/4 := by
  have hp := rapid_pos L w.horizon
  linarith only [w.small,mul_le_mul_of_nonneg_right w.inv hp.le]

theorem within : Within d L M :=
  clear_segment ((error_le L w.horizon).trans_lt (by linarith [w.error_small])) w.start w.stop

theorem slope_pos : 0 < a.slope d :=
  pos_of_mul_pos_right (zero_lt_one.trans_le w.transverse) w.inv_pos.le

theorem speed_lower (hs : s ∈ Icc 0 M) : 1/2 ≤ B * a.speed d s := by
  have hb := (abs_le.mp (a.speed_bound hs (w.within.mono hs.2))).1
  linarith only [w.small,w.transverse,mul_le_mul_of_nonneg_left hb w.inv_pos.le]

theorem increasing : StrictMonoOn (a.level d) (Icc 0 M) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 M) (a.level_cont d).continuousOn
  intro s hs
  rw [(a.level_deriv d s).deriv]
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num)
    (w.speed_lower (interior_subset hs))) w.inv_pos.le

theorem end_above : c < a.level d M := by
  have h := (abs_le.mp (a.offset_bound ⟨w.horizon,le_rfl⟩ w.within)).1
  unfold Face.offset at h
  linarith only [h,w.after]

theorem exists_time : ∃ t ∈ Icc 0 M, a.level d t = c :=
  intermediate_value_Icc w.horizon (a.level_cont d).continuousOn
    (show c ∈ Icc (a.level d 0) (a.level d M) from ⟨w.before.le,w.end_above.le⟩)

def time : ℝ := Classical.choose w.exists_time

theorem time_mem : w.time ∈ Icc 0 M := (Classical.choose_spec w.exists_time).1
theorem hit : a.level d w.time = c := (Classical.choose_spec w.exists_time).2

theorem time_open : w.time ∈ Ioo 0 M := by
  obtain ⟨h0,h1⟩ := w.time_mem
  exact ⟨h0.lt_of_ne (by intro h; exact w.before.ne (h.symm ▸ w.hit)),
    h1.lt_of_ne (by intro h; exact w.end_above.ne' (h ▸ w.hit))⟩

theorem unique (ht : t ∈ Icc 0 M) (hc : a.level d t = c) : t = w.time :=
  w.increasing.injOn ht w.time_mem (hc.trans w.hit.symm)

theorem first (ht : t ∈ Ico 0 w.time) : a.level d t < c := by
  rw [←w.hit]
  exact w.increasing ⟨ht.1,ht.2.le.trans w.time_mem.2⟩ w.time_mem ht.2

theorem free : Within d L w.time := w.within.mono w.time_mem.2

theorem ideal_eq : a.level d 0 + a.ideal d c * a.slope d = c := by
  rw [Face.ideal,div_mul_cancel₀ _ w.slope_pos.ne']
  ring

theorem ideal_mem : a.ideal d c ∈ Ioo 0 M := by
  have hp := rapid_pos L w.horizon
  have ha := w.after
  rw [Face.normal_predict] at ha
  exact ⟨div_pos (sub_pos.mpr w.before) w.slope_pos,
    (div_lt_iff₀ w.slope_pos).mpr (by linarith)⟩

theorem offset_eq : (w.time - a.ideal d c) * a.slope d = -a.offset d w.time := by
  linarith only [w.ideal_eq,w.hit,a.level_eq d w.time]

theorem cancel {x y : ℝ} (h : |x * a.slope d| ≤ y) : |x| ≤ B * y := by
  rw [abs_mul,abs_of_pos w.slope_pos] at h
  linarith only [mul_le_mul_of_nonneg_right w.transverse (abs_nonneg x),
    mul_le_mul_of_nonneg_left h w.inv_pos.le]

theorem time_error : |w.time - a.ideal d c| ≤ 2*B*rapid L M := by
  rw [show 2*B*rapid L M = B * (2*rapid L M) by ring]
  apply w.cancel
  rw [w.offset_eq,abs_neg]
  exact a.offset_bound w.time_mem w.free

end Window
end Bianchi32.Free
