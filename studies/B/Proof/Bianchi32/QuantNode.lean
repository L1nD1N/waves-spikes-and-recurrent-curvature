module
public import Bianchi32.QuantBlock

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Horizontal sections between consecutive blocks. A fixed fraction
of the central margin suffices to restart the transport estimates. -/

def Plan.layer (p : Plan) := (1/p.x)^5*p.T

structure Site (p : Plan) (d : Data) : Prop where
  high : Free.Above p.layer (walls (orbit d.val 0))
  bounded : Occ.total (orbit d.val 0) ≤ 8*p.T

def Node (p : Plan) (i : ℕ) (D : ℝ) (d : Data) (f : ℝ → Data) (x : ℝ) :=
  Row p.T i D d f x ∧ Aligned d (f x) (p.layer/2)

variable {p : Plan} {i : ℕ} {d : Data} {x D : ℝ} {f : ℝ → Data}

namespace Plan
variable (p : Plan)

theorem layer_eq : p.layer*p.x^5 = p.T := by
  have := p.x0
  unfold layer
  field_simp

theorem layer_top : p.layer ≤ p.T := mul_le_of_le_one_left p.T0.le
  (pow_le_one₀ p.a1.le (by linarith only [p.a2]))

theorem layer_deep : p.scale.A ≤ p.layer :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one p.a1.le
    (by linarith only [p.a2]) (by decide : 5 ≤ 6)) p.T0.le

theorem layer_bottom : 1000*(1+p.w) ≤ p.layer := by
  have hh : 1000*(1+p.scale.D+p.w) ≤ p.scale.A := p.scale.margin
  exact le_trans (by linarith only [hh,p.scale.duration]) p.layer_deep

theorem layer_wide : 11+p.w ≤ p.layer/2 := by linarith only [p.layer_bottom,p.w0]

theorem layer_floor : p.T ≤ p.x^6*(p.layer/4) := by
  have hh := mul_le_mul_of_nonneg_right p.large p.T0.le
  rw [←p.layer_eq] at hh ⊢
  linarith only [hh,mul_pos (show 0 < p.layer by linarith only [p.layer_wide,p.w0]) (pow_pos p.x0 5)]

end Plan

namespace Site
variable (h : Site p d)
include h

theorem log : limW (walls (orbit d.val 0)) (8*p.T) :=
  log_lim (Free.sector d 0) h.bounded

theorem interior (hc : Aligned d (f x) (p.layer/2)) :
    Free.Above (p.layer/2) (jet f x).Y := by
  intro j
  change _ ≤ coord j (walls (orbit (f x).val 0))
  linarith only [h.high j,(abs_le.mp (hc j)).1]

theorem size (hc : Aligned d (f x) (p.layer/2)) : limW (jet f x).Y (200*p.T) :=
  fun i => (abs_limit (hc i) (h.log i)).trans (by linarith only [p.layer_top,p.T0])

theorem unit (hc : Aligned d (f x) (p.layer/2)) : Co.unit (jet f x).P :=
  jet_unit p (fun i => (by linarith only [p.layer_wide,p.w0] : p.w/2 ≤ p.layer/2).trans
    (h.interior hc i))

theorem support (hc : Aligned d (f x) (p.layer/2)) :
    p.layer/4 ≤ (jet f x).j := by
  have hh := support_lower (h.unit hc)
    (by linarith only [p.layer_wide,p.w0] : 0 ≤ p.layer/2) (h.interior hc)
  linarith only [hh]

theorem past (hc : Aligned d (f x) (p.layer/2)) : 1 ≤ (jet f x).j :=
  (show 1 ≤ p.layer/4 by linarith only [p.layer_wide,p.w0]).trans (h.support hc)

theorem clear (hc : Aligned d (f x) (p.layer/2)) : Free.Above 11 (jet f x).Y :=
  fun i => (show 11 ≤ p.layer/2 by linarith only [p.layer_wide,p.w0]).trans (h.interior hc i)

theorem beam (hn : Node p i D d f x) : Beam p i 0 D f x := by
  obtain ⟨hr,hc⟩ := hn
  have hh := h.interior hc
  have hu := h.unit hc
  have hy := h.size hc
  have hg : Guard p D (limitQ p i 0) (limitE p i 0) (jet f x) := by
    rw [limitQ_zero,limitE_zero]
    refine ⟨hr.control,by linarith only [slack_small i],?_⟩
    exact (mul_le_of_le_one_left p.T0.le
      (sub_le_self 1 hr.control.qp)).trans (p.layer_floor.trans
        (mul_le_mul_of_nonneg_left (h.support hc) (pow_nonneg p.x0.le _)))
  refine ⟨hr.smooth,?_,hy,(hg.input hu hy (Or.inl hr.tilt)).vec,hg⟩
  filter_upwards [Free.near_above hr.smooth hh] with y he
  exact fun k => (by linarith only [p.layer_wide] : p.w ≤ p.layer/2-1).trans (he k)

end Site

end Bianchi32.Quant

