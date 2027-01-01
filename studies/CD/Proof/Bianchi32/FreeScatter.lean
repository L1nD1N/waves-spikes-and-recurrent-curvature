module
public import Bianchi32.FreeStable
public import Bianchi32.ScatterCriteria

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! The exact flight chain with the common-time one-wall map.
The same input criteria persist for a normalized neighborhood of the
starting point of each free leg. -/

variable {p : Scale} {e d : Data} {s t : ℝ} {i : Wall}

structure ScatterReady (p : Scale) : Prop where
  long : p.B*(2*p.L+100*p.B) ≤ p.D
  small : 100*p.B^2*tiny p.L ≤ 1

def Step (p : Scale) (i : Wall) (d : Data) (t : ℝ) : Prop :=
  t = p.D ∧ Scatter.Window d i p.L (p.A/2) p.D p.B

theorem ScatterReady.scale (h : ScatterReady p) : Scatter.Scale p.L (p.A/2) p.D p.B :=
  Scatter.scale_of_separation p.cut_pos.le (by linarith [p.inverse]) h.long h.small
    (by linarith [p.cut,p.duration,p.margin])

theorem Entry.window (en : Entry p d i) (h : ScatterReady p) :
    Scatter.Window d i p.L (p.A/2) p.D p.B := by
  refine Scatter.window h.scale en.cut ?_ ?_ ?_
  · intro j hj
    exact (show p.A/2 + 12*p.D ≤ p.A by linarith [p.margin,p.cut,p.duration]).trans (en.far j hj)
  · unfold Scatter.pt
    linarith only [mul_le_mul_of_nonneg_left en.incident p.inv_pos.le,p.transverse]
  · intro _
    exact p.transverse.trans (mul_le_mul_of_nonneg_left en.regular p.inv_pos.le)

theorem ScatterReady.passages (h : ScatterReady p) : Passages p (Step p) := by
  intro i d en
  have hw := en.window h
  exact ⟨p.D,⟨⟨p.duration,le_rfl⟩,hw.clear,hw.outgoing⟩,rfl,hw⟩

theorem Sample.itinerary (hs : Sample p d t) (h : ScatterReady p) :
    ∃ k, Chain p (height (walls (orbit d.val t))) (Step p) d t k ∧
      ((k:ℝ)+1)*p.A ≤ 48*p.H := hs.chain h.passages

namespace Gap

variable (g : Gap p d (.incoming i) (-p.L) s)
    (en : Entry p (advance d s) i) (he : Near p e d)
include g he

theorem incident_cut :
    coord i (walls (orbit e.val (g.stable e he).time)) = p.L :=
  neg_injective (g.stable e he).hit

theorem first_change :
    p.B*|orbit e.val (g.stable e he).time 0 - orbit d.val s 0| ≤ 1/20 := by
  have hh := g.direction_change he .curvature
  simp only [vel,coord,ray,add_sub_add_left_eq_sub,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  linarith only [hh]

include en

theorem perturbed_far (j : Wall) (hj : j ≠ i) :
    p.A/2 + 12*p.D ≤ coord j (walls (orbit e.val (g.stable e he).time)) := by
  have hh := en.far j hj
  rw [run_advance,add_zero] at hh
  linarith only [hh,(abs_le.mp (g.position_change he j)).1,p.margin,p.cut,p.duration]

theorem perturbed_speed :
    24 ≤ -p.B*coord i (vel (orbit e.val (g.stable e he).time)) := by
  have hi := en.incident
  rw [run_advance,add_zero] at hi
  have hd := g.direction_change he i
  have hv := mul_le_mul_of_nonneg_left (le_abs_self
    (coord i (vel (orbit e.val (g.stable e he).time)) - coord i (vel (orbit d.val s)))) p.inv_pos.le
  linarith only [hv,hd,mul_le_mul_of_nonneg_left hi p.inv_pos.le,p.transverse]

theorem perturbed_regular :
    p.B*p.a - 1/20 ≤ p.B*|orbit e.val (g.stable e he).time 0 + 8/5| := by
  have hx := en.regular
  rw [run_advance,add_zero] at hx
  have hh := abs_sub_le (orbit d.val s 0) (orbit e.val (g.stable e he).time 0) (-8/5)
  rw [abs_sub_comm (orbit d.val s 0) (orbit e.val (g.stable e he).time 0),
    neg_div,sub_neg_eq_add,sub_neg_eq_add] at hh
  linarith only [mul_le_mul_of_nonneg_left (hx.trans hh) p.inv_pos.le,g.first_change he]

theorem perturbed_window (h : ScatterReady p) (hslack : 101 ≤ p.B*p.a) :
    Scatter.Window (advance e (g.stable e he).time) i p.L (p.A/2) p.D p.B := by
  refine Scatter.window h.scale ?_ ?_ ?_ ?_
  · simpa only [Scatter.pt,run_advance,add_zero] using g.incident_cut he
  · intro j hj
    simpa only [Scatter.pt,run_advance,add_zero] using g.perturbed_far en he j hj
  · simpa only [Scatter.pt,run_advance,add_zero] using g.perturbed_speed en he
  · intro _
    simp only [Scatter.pt,run_advance,add_zero]
    linarith only [g.perturbed_regular en he,hslack]

end Gap
end Bianchi32.Free
