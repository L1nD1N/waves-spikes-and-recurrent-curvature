module
public import Bianchi32.QuantStop

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Bounds on the positions during a block. The estimate after each
passage is made from the central position, so it has no dependence on
the number of preceding contacts. -/

variable {p : Plan} {T x s c t u : ℝ} {e : Jet} {f : ℝ → Data} {τ : ℝ → ℝ}
  {a : Free.Face} {i : Wall} {d : Data}

theorem log_lim {q : State} (h : Sector q) (hb : Occ.total q ≤ T) :
    limW (walls q) T := by
  obtain ⟨hm,h₁,hu,h₂,_⟩ := Occ.log_bounds h hb
  have hv := (walls_nonneg h.1 h.2.2 h.2.1).2.2
  have h₃ : vv q ≤ T := by unfold vv; unfold Occ.total at hb; linarith
  intro i
  cases i
  · exact (abs_of_nonneg hm).trans_le h₁
  · exact (abs_of_nonneg hu).trans_le h₂
  · exact (abs_of_nonneg hv).trans_le h₃

theorem abs_limit {a b d c : ℝ} (h : |a-b| ≤ d) (hb : |b| ≤ c) : |a| ≤ c+d := by
  have hh := abs_sub_le a b 0
  rw [sub_zero,sub_zero] at hh
  linarith only [h,hb,hh]

def Range (p : Plan) (d : Data) (t : ℝ) :=
  ∀ s ∈ Icc 0 t, limW (walls (orbit d.val s)) (50*p.T)

theorem in_range (h : Occ.total (orbit d.val 0) ≤ 8*p.T)
    (ht : t ≤ p.scale.H) : Range p d t := by
  have hh := log_lim (Free.sector d 0) h
  change t ≤ 2*p.T at ht
  intro s hs i
  refine (abs_limit (wall_change d i s) (hh i)).trans ?_
  rw [abs_of_nonneg hs.1]
  linarith only [p.T0,hs.2,ht]

theorem Range.tail (h : Range p d (s+t+u)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Range p (advance (advance d s) t) u := by
  intro r hr
  rw [run_advance,run_advance]
  exact h _ ⟨by linarith only [hs,ht,hr.1],by linarith only [hr.2]⟩

theorem Glued.bound (h : Glued p f τ d a c s x)
    (g : Free.Gap p.scale d a c s) (hy : limW (walls (orbit d.val s)) (50*p.T)) :
    limW (jet (shift f τ) x).Y (60*p.T) := by
  intro j
  refine (abs_limit (h.position g j) (hy j)).trans ?_
  have hm : p.scale.A ≤ p.T := p.mass
  linarith only [hm,p.T0]

theorem Passage.bound_after (h : Passage p f τ d i s x)
    (g : Free.Gap p.scale d (.incoming i) (-p.scale.L) s)
    (hy : limW (walls (orbit d.val s)) (50*p.T)) :
    limW (jet (across p f τ) x).Y (200*p.T) := by
  intro j
  simp only [across,jet,shift,run_advance,add_zero]
  have hw := wall_change (shift f τ x) j p.scale.D
  have hb := abs_limit hw (h.bound g hy j)
  simp only [shift,run_advance,abs_of_nonneg p.scale.duration] at hb
  have hm : p.scale.A ≤ p.T := p.mass
  exact hb.trans (by linarith only [hm,p.T0,p.scale.margin,p.scale.cut])

theorem central_time (g : Free.Gap p.scale d a c s) : 0 < s :=
  by linarith only [g.length,p.scale.margin_pos]

theorem remaining {k : ℕ} (h : Free.Chain p.scale c (Free.Step p.scale) d t k) :
    0 < t := by
  induction h with
  | finish last => exact central_time last
  | bounce gap _ leave _ _ ih => linarith only [ih,central_time gap,leave.duration.1]

end Bianchi32.Quant

