module
public import Bianchi32.QuantModel
public import Bianchi32.QuantSection

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Scale-free control of speed and two independent transverse errors.
D is fixed separately at each initial parameter value. q bounds relative
errors and E is an absolute allowance in units of D. -/

structure Control (D q E : ℝ) (e : Jet) : Prop where
  dp : 0 < D
  qp : 0 ≤ q
  past : 0 < e.j
  lower : (1-q)*D*e.j ≤ |e.a|
  upper : |e.a| ≤ (1+q)*D*e.j
  cone : e.b ≤ q*|e.a|
  drift : e.b ≤ D*E

structure Guard (p : Plan) (D q E : ℝ) (e : Jet) : Prop extends Control D q E e where
  safe : q ≤ 1/4
  support : (1-q)*p.T ≤ p.x^6*e.j

variable {p : Plan} {D q E q' E' : ℝ} {e f : Jet}

theorem Control.mono (h : Control D q E e) (hq : q ≤ q') (hE : E ≤ E') :
    Control D q' E' e := by
  have hh := mul_le_mul_of_nonneg_right hq (mul_pos h.dp h.past).le
  refine ⟨h.dp,h.qp.trans hq,h.past,?_,?_,
    h.cone.trans (mul_le_mul_of_nonneg_right hq (abs_nonneg _)),
    h.drift.trans (mul_le_mul_of_nonneg_left hE h.dp.le)⟩
  · linarith only [hh,h.lower]
  · linarith only [hh,h.upper]

namespace Guard
variable (h : Guard p D q E e)
include h

theorem floor : p.T ≤ p.x^7*e.j := by
  have hh := mul_le_mul_of_nonneg_right h.safe p.T0.le
  have hp := mul_pos (pow_pos p.x0 6) h.past
  linarith only [h.support,hh,p.T0,mul_le_mul_of_nonneg_right p.x2 hp.le]

theorem speed : 0 < |e.a| :=
  lt_of_lt_of_le (mul_pos (mul_pos (by linarith only [h.safe]) h.dp) h.past) h.lower

theorem bound : e.b ≤ |e.a| :=
  h.cone.trans (mul_le_of_le_one_left h.speed.le (by linarith only [h.safe]))

theorem small (hu : unit e.P) (hy : limW e.Y (200*p.T)) : |e.a| ≤ 2000*D*p.T := by
  have hh := mul_le_mul_of_nonneg_right h.safe (mul_pos h.dp h.past).le
  have ht := mul_le_mul_of_nonneg_left (support_upper hu hy) h.dp.le
  linarith only [h.upper,hh,ht,mul_pos h.dp p.T0]

theorem section_vec (hu : unit e.P) (hy : limW e.Y (200*p.T))
    (hs : height e.U = 0 ∨ ∃ i : Wall, coord i e.U = 0 ∧ 1 ≤ p.x^8 * |coord i e.P|) :
    limW e.U (p.x^30*p.T*|e.a|) :=
  section_lim h.speed hu hy (unit_size hu) h.floor le_rfl h.bound hs

theorem input (hu : unit e.P) (hy : limW e.Y (200*p.T))
    (hs : height e.U = 0 ∨ ∃ i : Wall, coord i e.U = 0 ∧ 1 ≤ p.x^8 * |coord i e.P|) :
    Input p e := by
  refine ⟨hu,hy,(h.section_vec hu hy hs).mono ?_,h.floor,h.speed⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (power p.x1 (by decide)) p.T0.le) h.speed.le

end Guard

theorem Move.survive (h : Move p e f) (hj : 0 < e.j) :
    (1-p.eps)*e.j ≤ f.j ∧ (1-p.eps)*|e.a| ≤ |f.a| := by
  obtain ⟨d,hd,h₁,h₂⟩ := h.gain
  constructor
  · linarith only [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_right hd hj.le]
  · linarith only [(abs_le.mp h₂).1,mul_le_mul_of_nonneg_right hd (abs_nonneg e.a)]

end Bianchi32.Quant

