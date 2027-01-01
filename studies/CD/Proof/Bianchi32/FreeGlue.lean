module
public import Bianchi32.FreeGlueBase
public import Bianchi32.ScatterUnitPair

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiAttractor Filter Set Flight Transport
open scoped Topology Real

/-! The exact free section and the next observation after a wall.
The neighborhood assertions include both endpoints of the input arc. -/

variable {f : ℝ → Data} {x l r c s : ℝ} {a : Free.Face} {d : Data} {τ : ℝ → ℝ}
    {i : Wall} {p : Plan}

theorem shift_zero (h0 : f 0 = d) (ht : τ 0 = s) : shift f τ 0 = advance d s := by
  rw [shift,h0,ht]

theorem Glued.final_clear (h : Glued p f τ d .horizontal c s x)
    (g : Free.Gap p.scale d .horizontal c s)
    (hu : Free.Above p.scale.A (walls (orbit d.val s))) :
    ∀ᶠ z in 𝓝 x, Free.Above (p.scale.A/2) (jet (shift f τ) z).Y := by
  filter_upwards [h.source,h.stops] with z hn hs
  obtain ⟨w,hw⟩ := hs
  intro j
  rw [shift_Y,Free.position,hw]
  have hh := (abs_le.mp (g.position_change hn j)).1
  change _ ≤ coord j (walls (orbit (f z).val (g.stable (f z) hn).time))
  linarith only [hh,hu j,p.scale.margin_pos]

theorem jet_speed_error (p : Plan) (hu : Free.Above (p.w/2) (jet f x).Y) (i : Wall) :
    p.scale.B * |coord i (jet f x).P - Free.velocity f 0 i x| ≤ 1/2 := by
  have hb : 2*p.x^7 ≤ p.T^12 :=
    (mul_le p.x1 p.x2 (by decide : 7+1 ≤ 8)).trans
      ((p.xp (by decide)).trans (single p.T1 (by decide)))
  have hh := mul_le_mul_of_nonneg_left (jet_P_error p hu i) p.scale.inv_pos.le
  change p.x^7 * _ ≤ p.x^7 * _ at hh
  change p.x^7 * _ ≤ _
  linarith only [hh,p.coeff_tiny hb]

structure Passage (p : Plan) (f : ℝ → Data) (τ : ℝ → ℝ) (d : Data) (i : Wall)
    (s x : ℝ) : Prop extends Glued p f τ d (.incoming i) (-p.scale.L) s x where
  windows : ∀ᶠ z in 𝓝 x,
    Scatter.Window (shift f τ z) i p.w (p.scale.A/2) p.scale.D p.scale.B
  incoming : ∀ᶠ z in 𝓝 x, 24 ≤ -p.scale.B * Free.velocity (shift f τ) 0 i z
  outgoing : ∀ᶠ z in 𝓝 x,
    1 ≤ p.scale.B * Free.velocity (shift (shift f τ) (fun _ => p.scale.D)) 0 i z
  first : ∀ᶠ z in 𝓝 x, 100 ≤ p.scale.B * |orbit (shift f τ z).val 0 0|
  regular : ∀ᶠ z in 𝓝 x, 100 ≤ p.scale.B * |orbit (shift f τ z).val 0 0 + 8/5|
  exit : ∀ᶠ z in 𝓝 x, Free.Above p.w (jet (shift (shift f τ) (fun _ => p.scale.D)) z).Y
  after : Smooth (shift (shift f τ) (fun _ => p.scale.D)) x

theorem Glued.passage (h : Glued p f τ d (.incoming i) (-p.scale.L) s x)
    (g : Free.Gap p.scale d (.incoming i) (-p.scale.L) s)
    (en : Free.Entry p.scale (advance d s) i) : Passage p f τ d i s x := by
  have hw : ∀ᶠ z in 𝓝 x,
      Scatter.Window (shift f τ z) i p.w (p.scale.A/2) p.scale.D p.scale.B := by
    filter_upwards [h.source,h.stops] with z hn hs
    obtain ⟨w,hw⟩ := hs
    rw [shift,hw]
    exact g.perturbed_window en hn p.scattering p.excess
  refine ⟨h,hw,?_,?_,?_,?_,?_,Scatter.Family.flow_smooth h.smooth p.scale.D⟩
  · filter_upwards [h.source,h.stops] with z hn hs
    obtain ⟨w,hw⟩ := hs
    rw [shift_vel,Free.velocity,hw]
    exact g.perturbed_speed en hn
  · filter_upwards [hw] with z hz
    rw [shift_vel]
    exact hz.outgoing
  · filter_upwards [h.source,h.stops] with z hn hs
    obtain ⟨w,hw⟩ := hs
    rw [shift,run_advance,add_zero,hw]
    change 100 ≤ p.scale.B * |orbit (f z).val (g.stable (f z) hn).time 0|
    have hc := en.first
    rw [run_advance,add_zero] at hc
    have hh := abs_sub_le (orbit d.val s 0) (orbit (f z).val (g.stable (f z) hn).time 0) 0
    rw [sub_zero,sub_zero,abs_sub_comm (orbit d.val s 0)] at hh
    linarith only [mul_le_mul_of_nonneg_left (hc.trans hh) p.scale.inv_pos.le,
      g.first_change hn,p.excess]
  · filter_upwards [h.source,h.stops] with z hn hs
    obtain ⟨w,hw⟩ := hs
    rw [shift,run_advance,add_zero,hw]
    exact le_trans (by linarith only [p.excess]) (g.perturbed_regular en hn)
  · filter_upwards [hw] with z hz
    simp only [jet,shift,run_advance,add_zero]
    simpa only [Scatter.pt,shift,run_advance] using hz.above_out

theorem glue_incoming (p : Plan) (g : Free.Gap p.scale d (.incoming i) (-p.scale.L) s)
    (en : Free.Entry p.scale (advance d s) i)
    (hz : 0 ∈ Icc l r) (h0 : f 0 = d) (hf : ∀ y ∈ Icc l r, Smooth f y)
    (hn : ∀ y ∈ Icc l r, ∀ᶠ z in 𝓝 y, Free.Near p.scale (f z) d) :
    ∃ τ : ℝ → ℝ, τ 0 = s ∧ ∀ y ∈ Icc l r, Passage p f τ d i s y := by
  obtain ⟨τ,hτ,hh⟩ := glue p g hz h0 hf hn
  exact ⟨τ,hτ,fun y hy => (hh y hy).passage g en⟩

namespace Passage

variable (h : Passage p f τ d i s x)
include h

theorem before : ∀ᶠ z in 𝓝 x, Free.Above p.w (jet (shift f τ) z).Y :=
  h.windows.mono fun _ hz => hz.above_in

theorem incident_speed :
    23 ≤ -p.scale.B * coord i (jet (shift f τ) x).P := by
  have he := jet_speed_error p h.above i
  have hu := mul_le_mul_of_nonneg_left (le_abs_self
    (coord i (jet (shift f τ) x).P - Free.velocity (shift f τ) 0 i x)) p.scale.inv_pos.le
  linarith only [he,hu,h.incoming.self_of_nhds]

theorem exit_speed :
    1/2 ≤ p.scale.B * coord i (jet (shift (shift f τ) (fun _ => p.scale.D)) x).P := by
  let F := shift (shift f τ) (fun _ => p.scale.D)
  have hc : Free.Above (p.w/2) (jet F x).Y :=
    fun j => (show p.w/2 ≤ p.w by linarith only [p.w0]).trans (h.exit.self_of_nhds j)
  have he := jet_speed_error p hc i
  have hu := mul_le_mul_of_nonneg_left (neg_le_abs
    (coord i (jet F x).P - Free.velocity F 0 i x)) p.scale.inv_pos.le
  have hv : 1 ≤ p.scale.B * Free.velocity F 0 i x := h.outgoing.self_of_nhds
  change _ ≤ p.scale.B * coord i (jet F x).P
  linarith only [he,hu,hv]

end Passage
end Bianchi32.Quant
