module
public import Bianchi32.QuantAllowance
public import Bianchi32.FreeGlue
public import Bianchi32.ScatterJet

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Accounting for one arrival and (when needed) the observation
past the corresponding wall. -/

variable {p : Plan} {q D E x s c : ℝ} {e m : Jet} {f : ℝ → Data} {τ : ℝ → ℝ}
  {a : Free.Face} {i : Wall} {d : Data}

theorem Plan.half (p : Plan) {Y : W} (h : Free.Above p.w Y) :
    Free.Above (p.w/2) Y :=
  fun i => (half_le_self p.w0.le).trans (h i)

theorem Glued.unit (h : Glued p f τ d a c s x) : Co.unit (jet (shift f τ) x).P :=
  jet_unit p h.above

theorem Glued.move (h : Glued p f τ d a c s x) (g : Free.Gap p.scale d a c s)
    (hu : Input p (jet f x)) : Move p (jet f x) (jet (shift f τ) x) := by
  obtain ⟨t,r,ht,hr,he⟩ := free_step p h.stops g.upper h.input
    (p.half h.source.self_of_nhds.clear) hu.speed le_rfl hu.vec
  exact hu.flight ht hr he h.unit

def across (p : Plan) (f : ℝ → Data) (τ : ℝ → ℝ) :=
  shift (shift f τ) (fun _ => p.scale.D)

theorem bounce_vec (h : Approx p |e.a| m (e.bounce i)) (g : Move p e m)
    (hj : 0 < e.j) (hu : limW e.U (p.x^30 * p.T * |e.a|)) :
    limW m.U (p.x^50 * p.T * |m.a|) := by
  have ha : |e.a| ≤ 2*|m.a| := by
    linarith only [(g.survive hj).2,mul_le_mul_of_nonneg_right p.eps_small (abs_nonneg e.a),
      abs_nonneg e.a]
  have h₁ : p.w^400 ≤ p.x^30*p.T :=
    (p.wp (by decide)).trans (le_mul_of_one_le_left p.T0.le (one_le_pow₀ p.x1))
  have h₂ : 8*p.x^30 ≤ p.x^50 := mul_le p.x1 (by linarith only [p.large]) (by decide)
  intro k
  have hv := abs_sub_le (coord k m.U) (coord k (reflect i e.U)) 0
  rw [sub_zero,sub_zero] at hv
  apply hv.trans
  refine le_trans (add_le_add (h.vec k) (hu.reflect i k)) ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ (abs_nonneg e.a),
    mul_le_mul_of_nonneg_left ha (mul_nonneg (pow_nonneg p.x0.le 30) p.T0.le),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg p.T0.le (abs_nonneg m.a))]

namespace Passage
variable (h : Passage p f τ d i s x)
include h

theorem negative : coord i (jet (shift f τ) x).P < 0 :=
  neg_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h.incident_speed)
    (neg_nonpos.mpr p.scale.inv_pos.le)

theorem normal :
    1 ≤ p.x^8 * |coord i (jet (shift f τ) x).P| := by
  have hv := h.incident_speed
  rw [neg_mul,←mul_neg] at hv
  have hh : 23 ≤ p.x^7 * (-coord i (jet (shift f τ) x).P) := hv
  rw [abs_of_neg h.negative]
  exact ((show (1:ℝ) ≤ 23 by norm_num).trans hh).trans
    (mul_le_mul_of_nonneg_right (power p.x1 (by decide)) (neg_pos.mpr h.negative).le)

theorem exit_unit : Co.unit (jet (across p f τ) x).P :=
  jet_unit p (p.half h.exit.self_of_nhds)

theorem scatter (h₁ : Guard p D q E (jet (shift f τ) x))
    (h₂ : limW (jet (shift f τ) x).Y (200*p.T)) :
    Move p (jet (shift f τ) x) (jet (across p f τ) x) ∧
    limW (jet (across p f τ) x).U (p.x^50*p.T*|(jet (across p f τ) x).a|) := by
  have hs := h₁.input h.unit h₂ (Or.inr ⟨i,h.incident.2,h.normal⟩)
  have he := (scatter_jet p h.windows h.smooth hs.speed le_rfl hs.vec).2
  have hh := hs.bounce h.negative he h.exit_unit
  exact ⟨hh,bounce_vec he hh hs.future
    (h₁.section_vec h.unit h₂ (Or.inr ⟨i,h.incident.2,h.normal⟩))⟩

end Passage
end Bianchi32.Quant

