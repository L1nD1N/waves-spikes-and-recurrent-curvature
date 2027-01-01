module
public import Bianchi32.FreeChain
public import Bianchi32.FreeImplicit

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! Window choices on overlapping neighborhoods give the same stopping
time. This permits a different comparison horizon for every nearby input. -/

variable {a : Face} {p : Scale} {e d : Data} {c s L M B L' M' B' : ℝ}

theorem Window.eq_time (w : Window d a c L M B) (v : Window d a c L' M' B') :
    w.time = v.time := by
  rcases lt_trichotomy w.time v.time with h|h|h
  · exact ((v.first ⟨w.time_mem.1,h⟩).ne w.hit).elim
  · exact h
  · exact ((w.first ⟨v.time_mem.1,h⟩).ne v.hit).elim

namespace Stable

variable (h : Stable p e a c s)
include h

theorem window : Window e a c (p.L/2) (a.ideal e c+3/4) p.B :=
  h.windows _ ⟨by linarith,by linarith⟩

def time : ℝ := h.window.time

theorem time_eq (w : Window e a c L M B) : h.time = w.time := h.window.eq_time w

theorem hit : a.level e h.time = c := h.window.hit

theorem within : Within e (p.L/2) h.time := h.window.free

theorem time_pos : 0 < h.time := h.window.time_open.1

theorem horizon (hs : s ≤ p.H) : a.ideal e c+3/4 ≤ 2*p.H+2 := by
  linarith only [(abs_le.mp h.close).2,hs,p.horizon,p.H_pos]

theorem time_error (hs : s ≤ p.H) : |h.time - a.ideal e c| ≤ 2*p.B*p.err :=
  h.window.time_error.trans (mul_le_mul_of_nonneg_left
    (p.err_le h.window.horizon (h.horizon hs)) (mul_nonneg (by norm_num) p.inv_pos.le))

theorem time_close (hs : s ≤ p.H) : |h.time-s| ≤ p.A/500 := by
  refine (abs_sub_le _ (a.ideal e c) _).trans ?_
  linarith only [h.close,h.time_error hs,p.size,p.err_bound]

theorem section_error (hs : s ≤ p.H) (i : Wall) :
    |coord i (walls (orbit e.val h.time)) - coord i (prediction e (a.ideal e c))|
      ≤ 13*p.B*p.err :=
  (h.window.section_error i).trans (mul_le_mul_of_nonneg_left
    (p.err_le h.window.horizon (h.horizon hs)) (mul_nonneg (by norm_num) p.inv_pos.le))

theorem dir_error (hs : s ≤ p.H) (i : Wall) :
    |coord i (vel (orbit e.val h.time)) - coord i (vel (orbit e.val 0))| ≤ p.err :=
  (h.window.dir_error i).trans (p.err_le h.window.horizon (h.horizon hs))

theorem slope : 1 ≤ p.B * a.slope e := h.window.transverse

theorem crossing : 1/2 ≤ p.B * a.speed e h.time := h.window.speed_lower h.window.time_mem

end Stable

namespace Gap

variable (g : Gap p d a c s)
include g

theorem near : Near p d d :=
  Near.refl (g.clear 0 ⟨le_rfl,by linarith only [g.length,p.margin_pos]⟩)

theorem time_self : (g.stable d g.near).time = s :=
  ((g.stable d g.near).time_eq g.window).trans g.exact_time

theorem advance_self : advance d (g.stable d g.near).time = advance d s := by rw [g.time_self]

theorem time_change (he : Near p e d) :
    |(g.stable e he).time-s| ≤ p.A/500 := (g.stable e he).time_close g.upper

theorem position_change (he : Near p e d) (i : Wall) :
    |coord i (walls (orbit e.val (g.stable e he).time)) -
      coord i (walls (orbit d.val s))| ≤ p.A/100 := by
  have hn := g.stable e he
  have hm : s ∈ Icc 0 p.H := ⟨by linarith only [g.length,p.margin_pos],g.upper⟩
  have hp := he.pred hm i
  have hv : |coord i (prediction e (a.ideal e c)) - coord i (prediction e s)| ≤ p.A/1000*6 := by
    rw [predict,predict,add_sub_add_left_eq_sub,←sub_mul,abs_mul]
    exact mul_le_mul hn.close (vel_bound (sector e 0) i) (abs_nonneg _)
      ((abs_nonneg _).trans hn.close)
  have hc := wall_close hm g.clear i
  have hz := hn.section_error g.upper i
  have h1 := abs_le.mp hp
  have h2 := abs_le.mp hv
  have h3 := abs_le.mp hc
  have h4 := abs_le.mp hz
  rw [abs_le]
  constructor <;> linarith only [h1,h2,h3,h4,p.err_bound,p.err_small,p.radius_pos_bound,p.size]

theorem direction_change (he : Near p e d) (i : Wall) :
    p.B*|coord i (vel (orbit e.val (g.stable e he).time)) -
      coord i (vel (orbit d.val s))| ≤ 1/10 := by
  have hm : s ∈ Icc 0 p.H := ⟨by linarith only [g.length,p.margin_pos],g.upper⟩
  have hc := (g.stable e he).dir_error g.upper i
  have hv := dir_close hm g.clear i
  rw [abs_sub_comm] at hv
  have hh := (abs_sub_le _ _ _).trans (add_le_add hc ((abs_sub_le _ _ _).trans
    (add_le_add (he.dir i) hv)))
  linarith only [mul_le_mul_of_nonneg_left hh p.inv_pos.le,p.err_bound,p.radius_dir]

end Gap
end Bianchi32.Free
