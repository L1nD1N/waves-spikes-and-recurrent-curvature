module
public import Bianchi32.QuantBeam

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Induction on the finite central itinerary. The varied trajectories
need not have a prescribed itinerary outside the selected interval. -/

structure Row (T : ℝ) (i : ℕ) (D : ℝ) (d : Data) (f : ℝ → Data) (x : ℝ) : Prop where
  smooth : Smooth f x
  level : ∀ᶠ y in 𝓝 x, height (jet f y).Y = height (walls (orbit d.val 0))
  tilt : height (jet f x).U = 0
  control : Control D (slack i) (T*taper i) (jet f x)

def Follows (d e : Data) (t : ℝ) := ∃ s : ℝ, t/2 ≤ s ∧ e = advance d s
def Aligned (d e : Data) (R : ℝ) :=
  ∀ i, |coord i (walls (orbit e.val 0)) - coord i (walls (orbit d.val 0))| ≤ R

variable {p : Plan} {i n k : ℕ} {D : ℝ → ℝ} {Z c x r t u s : ℝ}
  {d e a : Data} {f : ℝ → Data} {τ : ℝ → ℝ}

theorem Follows.trans (h : Follows d e s) (h' : Follows e a t) :
    Follows d a (s+t) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := h'
  exact ⟨v+w,by linarith only [hv,hw],advance_add _ _ _⟩

theorem Follows.delay (d : Data) (ht : 0 ≤ t) : Follows d (advance d t) t :=
  ⟨t,half_le_self ht,rfl⟩

theorem Glued.row (h : Glued p f τ d .horizontal c t x)
    (g : Free.Gap p.scale d .horizontal c t)
    (b : Beam p i n (D x) f x) (hb : Funded p i) (hn : (n:ℝ)+1 ≤ p.x^8) :
    Row (2*p.T) (i+1) (D x) (advance d t) (shift f τ) x := by
  have he := b.arrival g h hb hn
  have hw := hb.finish (n := n+1) (by rwa [Nat.cast_succ])
  refine ⟨h.smooth,?_,h.horizontal.2,he.toControl.mono hw.1 hw.2⟩
  filter_upwards [h.onFace] with y hy
  rw [run_advance,add_zero]
  have hc : height (walls (orbit d.val t)) = c := g.hit
  rw [hc]
  exact hy

theorem Glued.aligned (h : Glued p f τ d .horizontal c t x)
    (g : Free.Gap p.scale d .horizontal c t) :
    Aligned (advance d t) (shift f τ x) (p.scale.A/100) := by
  intro j
  rw [run_advance d,add_zero]
  exact h.position g j

theorem follow_chain (h : Free.Chain p.scale c (Free.Step p.scale) d t k)
    (hb : Funded p i) (hy : Range p d t)
    (hn : (n:ℝ)+2*((k:ℝ)+1) ≤ p.x^8)
    (hr : 0 < r) (hz : ∀ y ∈ Icc (-r) r, D y ≤ Z)
    (hc : widthCost p Z*r ≤ 1/p.x^22) (h0 : f 0 = d)
    (hf : ∀ y ∈ Icc (-r) r, Beam p i n (D y) f y) :
    ∃ g : ℝ → Data, g 0 = advance d t ∧ ∀ x ∈ Icc (-r) r,
      Row (2*p.T) (i+1) (D x) (advance d t) g x ∧
      Aligned (advance d t) (g x) (p.scale.A/100) ∧ Follows (f x) (g x) t := by
  have hmid : 0 ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  induction h generalizing n f with
  | @finish d t last =>
    obtain ⟨τ,hτ,hh⟩ := glue p last hmid h0 (fun x hx => (hf x hx).smooth)
      (beam_near h0 hf hz hc)
    refine ⟨shift f τ,shift_zero h0 hτ,?_⟩
    intro x hx
    have hg := hh x hx
    rw [Nat.cast_zero] at hn
    exact ⟨hg.row last (hf x hx) hb (by linarith only [hn]),hg.aligned last,
      τ x,hg.duration,rfl⟩
  | @bounce d s t u j k gap enter leave pass tail ih =>
    obtain ⟨ht,_⟩ := pass
    subst t
    obtain ⟨τ,hτ,hh⟩ := glue_incoming p gap enter hmid h0 (fun x hx => (hf x hx).smooth)
      (beam_near h0 hf hz hc)
    rw [Nat.cast_succ] at hn
    have hs := (central_time gap).le
    have ht := p.scale.duration
    have hu := remaining tail
    have hw := hy s ⟨hs,by linarith only [ht,hu]⟩
    have hbase : across p f τ 0 = advance (advance d s) p.scale.D :=
      shift_zero (shift_zero h0 hτ) rfl
    have hin (x : ℝ) (hx : x ∈ Icc (-r) r) :=
      (hf x hx).through gap (hh x hx) hb
        (by linarith only [hn,Nat.cast_nonneg (α := ℝ) k]) hw
    obtain ⟨g,hg,H⟩ := ih (n := n+2) (hy.tail hs ht)
      (by push_cast; linarith only [hn]) hbase hin
    rw [advance_add,advance_add,←add_assoc s] at hg H
    refine ⟨g,hg,?_⟩
    intro x hx
    obtain ⟨hrow,hal,hf'⟩ := H x hx
    have hm : Follows (f x) (shift f τ x) s := ⟨τ x,(hh x hx).duration,rfl⟩
    exact ⟨hrow,hal,(hm.trans (Follows.delay _ ht)).trans hf'⟩

end Bianchi32.Quant

