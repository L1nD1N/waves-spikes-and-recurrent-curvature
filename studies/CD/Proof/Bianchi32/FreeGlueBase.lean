module
public import Bianchi32.FreeGlueNear

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiAttractor Filter Set Flight Transport
open scoped Topology Real

/-! A single time function on an entire arc. Each witness of stability
uses its own horizon. The corresponding hitting time is unique even
when constructed with a different horizon. -/

variable {f : ℝ → Data} {x l r c s : ℝ} {a : Free.Face} {d : Data} {τ : ℝ → ℝ}
    {i : Wall} {p : Plan}

def arrival (p : Plan) (a : Free.Face) (c s : ℝ) (e : Data) : ℝ := by
  classical
  exact if h : Free.Stable p.scale e a c s then h.time else 0

theorem arrival_eq {e : Data} (h : Free.Stable p.scale e a c s) :
    arrival p a c s e = h.time := by
  simp only [arrival,dite_eq_left h]

structure Glued (p : Plan) (f : ℝ → Data) (τ : ℝ → ℝ) (d : Data) (a : Free.Face) (c s x : ℝ) :
    Prop where
  source : ∀ᶠ z in 𝓝 x, Free.Near p.scale (f z) d
  stops : Free.Stops f x τ p.scale a c s
  input : Smooth f x
  smooth : Smooth (shift f τ) x
  time : ContDiffAt ℝ 1 τ x
  duration : s/2 ≤ τ x
  close : |τ x-s| ≤ p.scale.A/500
  clear : ∀ᶠ z in 𝓝 x, Free.Above (p.w/2) (jet (shift f τ) z).Y
  onFace : ∀ᶠ z in 𝓝 x, a.normal (jet (shift f τ) z).Y = c
  face : a.normal (jet (shift f τ) x).U = 0

namespace Glued

variable (h : Glued p f τ d a c s x)
include h

theorem hit : a.normal (jet (shift f τ) x).Y = c := h.onFace.self_of_nhds

theorem above : Free.Above (p.w/2) (jet (shift f τ) x).Y := h.clear.self_of_nhds

theorem positive : 0 < τ x := by
  obtain ⟨w,hw⟩ := h.stops.self_of_nhds
  exact hw.symm ▸ w.time_pos

theorem position (g : Free.Gap p.scale d a c s) (j : Wall) :
    |coord j (jet (shift f τ) x).Y - coord j (walls (orbit d.val s))| ≤ p.scale.A/100 := by
  obtain ⟨w,hw⟩ := h.stops.self_of_nhds
  rw [shift_Y,Free.position,hw]
  exact g.position_change h.source.self_of_nhds j

theorem velocity (g : Free.Gap p.scale d a c s) (j : Wall) :
    p.scale.B * |Free.velocity (shift f τ) 0 j x - coord j (Free.vel (orbit d.val s))| ≤ 1/10 := by
  obtain ⟨w,hw⟩ := h.stops.self_of_nhds
  rw [shift_vel,Free.velocity,hw]
  exact g.direction_change h.source.self_of_nhds j

end Glued

theorem glue (p : Plan) (g : Free.Gap p.scale d a c s) (hz : 0 ∈ Icc l r) (h0 : f 0 = d)
    (hf : ∀ y ∈ Icc l r, Smooth f y)
    (hn : ∀ y ∈ Icc l r, ∀ᶠ z in 𝓝 y, Free.Near p.scale (f z) d) :
    ∃ τ : ℝ → ℝ, τ 0 = s ∧ ∀ y ∈ Icc l r, Glued p f τ d a c s y := by
  let τ (y : ℝ) := arrival p a c s (f y)
  have he (y) (hy : y ∈ Icc l r) : Free.Stops f y τ p.scale a c s := by
    filter_upwards [hn y hy] with z h
    exact ⟨g.stable (f z) h,arrival_eq _⟩
  refine ⟨τ,?_,?_⟩
  · obtain ⟨w,hw⟩ := (he 0 hz).self_of_nhds
    subst d
    exact hw.trans g.time_self
  intro y hy
  have hh := he y hy
  have hs := hf y hy
  have hc : |τ y-s| ≤ p.scale.A/500 := by
    obtain ⟨w,hw⟩ := hh.self_of_nhds
    rw [hw]
    exact w.time_close g.upper
  refine ⟨hn y hy,hh,hs,free_smooth p hh hs,(hh.travel hs).time_smooth hs,?_,hc,?_,
    free_near p hh,free_face p hh hs⟩
  · linarith only [(abs_le.mp hc).1,g.length,p.scale.margin_pos]
  · filter_upwards [hh] with z hz'
    obtain ⟨w,hw⟩ := hz'
    simp only [jet,shift,run_advance,add_zero,hw]
    exact w.within _ ⟨w.time_pos.le,le_rfl⟩

theorem Glued.horizontal (h : Glued p f τ d .horizontal c s x) :
    height (jet (shift f τ) x).Y = c ∧ height (jet (shift f τ) x).U = 0 := ⟨h.hit,h.face⟩

theorem Glued.incident (h : Glued p f τ d (.incoming i) (-p.scale.L) s x) :
    coord i (jet (shift f τ) x).Y = p.w ∧ coord i (jet (shift f τ) x).U = 0 :=
  ⟨neg_injective h.hit,neg_eq_zero.mp h.face⟩

end Bianchi32.Quant
