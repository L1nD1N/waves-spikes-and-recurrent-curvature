module
public import Bianchi32.QuantSeed

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Central.Final

/-! The terminal lift is chosen only once, on a uniform neighborhood
of the compact family. Flatness is measured in this lift even at the
two endpoints of the transported interval. -/

variable {O : Set Data} {W : Occ.Window O} {l : Ladder W} {p : Plan}
  {K i : ℕ} {d : Data} {c : Center} {r ρ ε x : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}
  {C : Set Center} {h : Trace l K c}

def ChartReady (C : Set Center) (ρ : ℝ) :=
  ∀ {c : Center} {T : ℝ} {f : ℝ → Data} {S : Set ℝ} {z : ℝ},
    c ∈ C → 1 ≤ T → z ∈ S → RayAt (f z) T (c 0) (c 1) (c 2) (c 3) →
    (∀ x ∈ S, Smooth f x) → (∀ x ∈ S, Free.Above 11 (jet f x).Y) →
    (∀ x ∈ S, height (jet f x).Y = height (jet f z).Y) →
    (∀ x ∈ S, Physical T ρ (f x) (f z)) → Nonempty (Chart c T ρ f S z)

theorem top_height (h : Trace l K c) : c 3 ≤ 100 := by
  have hh := seclim_height_le (at_mark h le_rfl).log
  rw [height_eq (c := c) (d := mark h K) h.terminal] at hh
  apply le_of_mul_le_mul_left _ (l.tp K)
  change |l.t K * c 3| ≤ 2*(8*l.t K) at hh
  linarith only [hh,le_abs_self (l.t K*c 3),l.tp K]

theorem physical_on (h₀ : 0 < r)
    (b : ∀ y ∈ Icc (-r) r, Beam p i 0 (D y) f y)
    (hz : ∀ y ∈ Icc (-r) r, D y ≤ 1) (hc : widthCost p 1*r ≤ ρ)
    (hx : x ∈ Icc (-r) r) : Physical p.T ρ (f x) (f 0) := by
  have hm : 0 ∈ Icc (-r) r := ⟨neg_nonpos.mpr h₀.le,h₀.le⟩
  have hv := (mul_le_mul_of_nonneg_left (abs_le.mpr hx)
    (by unfold widthCost; have := p.x0; have := p.T0; positivity : 0 ≤ widthCost p 1)).trans hc
  constructor
  · intro j
    have hh := arc_displacement hm
      (fun y hy => (Free.position_smooth (b y hy).smooth (τ := 0)
        contDiffAt_const j).differentiableAt one_ne_zero)
      (D := widthCost p 1*p.T)
      (fun y hy => by rw [←jet_pos]; exact (b y hy).positions (hz _ hy) j) hx
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right hv p.T0.le])
  · intro j
    exact (arc_displacement hm
      (fun y hy => (Free.velocity_smooth (b y hy).smooth (τ := 0)
        contDiffAt_const j).differentiableAt one_ne_zero)
      (fun y hy => (b y hy).velocity (hz _ hy) j) hx).trans hv

namespace Ribbon
variable (H : Ribbon h D K f r)
include H

theorem chart (hc : c ∈ C) (ht : ChartReady C ρ) (hr : 0 < r)
    (hd : Rates l D r) (hw : l.X^10000 * (l.t K*r) ≤ ρ) :
    Nonempty (Chart c (l.t K) ρ f (Icc (-r) r) 0) := by
  let p := l.atIndex K K
  have hs : Site p (mark h K) := at_mark h le_rfl
  have h₀ : 0 ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  have ht₀ := (H.row 0 h₀).1.level.self_of_nhds
  have he : widthCost p 1*r ≤ ρ :=
    (le_mul_of_one_le_left (by unfold widthCost; have := p.x0; have := p.T0; positivity)
      (one_le_pow₀ p.x1)).trans (l.width le_rfl hr.le hw)
  refine ht hc (l.t1 K) h₀ (by rw [H.center]; exact h.terminal)
    (fun x hx => (H.row _ hx).1.smooth) (fun x hx => hs.clear (H.row _ hx).2)
    (fun x hx => (H.row _ hx).1.level.self_of_nhds.trans ht₀.symm) ?_
  exact fun _ hx => physical_on hr (fun _ hy => hs.beam (H.row _ hy))
    (fun _ hy => (hd _ hy).1) he hx

theorem data_cont : ContinuousOn f (Icc (-r) r) := by
  have hu : ContinuousOn (fun z => (f z).val) (Icc (-r) r) :=
    fun x hx => (show ContDiffAt ℝ 1 (fun z => (f z).val) x from
      (H.row x hx).1.smooth).continuousAt.continuousWithinAt
  exact continuousOn_iff_continuous_domRestrict.mpr
    (hu.domRestrict.subtype_mk (fun z => (f z).property))

theorem terminal_tangent (A : Chart c (l.t K) ρ f (Icc (-r) r) 0)
    (hx : x ∈ Icc (-r) r) :
    deriv A.p x = (jet f x).a * √3 ∧ |deriv A.q x| ≤ 300 * (jet f x).b ∧
    |deriv A.lam x| ≤ 300 * (jet f x).b := by
  have hr := (H.row x hx).1.level
  have hn := A.near x hx (hr.mono fun _ hy => hy.trans hr.self_of_nhds.symm)
  obtain ⟨hp,hq,hl⟩ := A.diff x hx
  have hs := section_jet (A.smooth _ hx) (l.tp K) hp hq hl hn (A.clear _ hx)
  exact ⟨hs.recover.1,hs.terminal ((A.upper _ hx).le.trans (top_height h))⟩

end Ribbon
end Bianchi32.Quant

