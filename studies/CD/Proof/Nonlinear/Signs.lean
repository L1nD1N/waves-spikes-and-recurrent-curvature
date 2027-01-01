module
public import Nonlinear.Colors
public import Nonlinear.Initial

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Gate Ehlers

/-! A purely spacetime comparison once the quadratic Weyl formulas
are identified with the vacuum metric. We use only signs and avoid
ratios across the zero set. -/

variable {x : Bianchi32.Data} {ε : ℝ}

def positiveValue : ℝ := 9312 + 5376 * Real.sqrt 3

theorem positiveValue_pos : 0 < positiveValue := by unfold positiveValue; positivity

/-- All fixed or moving points on a right half-line have the same limits
at the designated times. -/
def Alternates (x : Bianchi32.Data) : Prop :=
  ∃ (T S : ℕ → ℝ) (q : State), Repeated.Returns x.val T q ∧
    Tendsto S atTop atTop ∧ ∀ (ε L : ℝ) (ξ : ℕ → ℝ), (∀ᶠ j in atTop, L ≤ ξ j) →
      Tendsto (fun j => (invariants x ε (T j) (ξ j)).1) atTop (𝓝 (-441/256)) ∧
      Tendsto (fun j => invariants x ε (S j) (ξ j)) atTop (𝓝 (positiveValue,0))

def PositiveTail (x : Bianchi32.Data) : Prop :=
  ∀ (ε L : ℝ) (ξ : ℝ → ℝ), (∀ᶠ t in atTop, L ≤ ξ t) →
    Tendsto (fun t => invariants x ε t (ξ t)) atTop (𝓝 (positiveValue,0))

theorem alternating (hx : Typical x.val) : Alternates x := by
  obtain ⟨T,q,r⟩ := hx.crossing
  obtain ⟨S,hS,hk⟩ := hx.kasner
  have hh : 0 < 2 - q 1 ∧ q 5 = 0 ∧ q 2 = 0 := by
    rcases r.center with rfl|rfl <;> norm_num [Repeated.visitCenter,Bianchi51.flip]
  have hd : 0 < 2 - Trap.sharp 1 := by
    change 0 < 2 - Real.sqrt 3
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨T,S,q,r,hS,?_⟩
  intro ε L ξ hξ
  constructor
  · have hj := transformedJet_returns x ε r r.late r.approach hh.1 hh.2.1 hh.2.2 hξ
    have hu := (Wedge.scalars_smooth.continuous.tendsto _).comp hj
    have hv := hu.fst_nhds
    rw [invariant_return r.center] at hv
    exact hv
  · have hj := transformedJet_returns x ε r hS hk hd rfl rfl hξ
    have hu := (Wedge.scalars_smooth.continuous.tendsto _).comp hj
    rw [invariant_kasner] at hu
    exact hu

theorem positive_end (hx : Quiet x.val) : PositiveTail x := by
  intro ε L ξ hξ
  have hj := transformedJet_sharp x ε hx tendsto_id hξ
  have hu := (Wedge.scalars_smooth.continuous.tendsto _).comp hj
  rw [invariant_kasner] at hu
  exact hu

theorem Alternates.signs (h : Alternates x) (ε L : ℝ) (ξ : ℝ → ℝ)
    (hξ : ∀ᶠ t in atTop, L ≤ ξ t) (u : ℝ) :
    ∃ t v : ℝ, u < t ∧ t < v ∧
      (invariants x ε t (ξ t)).1 < 0 ∧ 0 < (invariants x ε v (ξ v)).1 := by
  obtain ⟨T,S,q,r,hs,h⟩ := h
  have hn := (h ε L (ξ ∘ T) (r.late.eventually hξ)).1
  have hp := (h ε L (ξ ∘ S) (hs.eventually hξ)).2.fst_nhds
  obtain ⟨j,hj,hj'⟩ := ((r.late.eventually (eventually_gt_atTop u)).and
    (hn.eventually_lt_const (by norm_num : -(441:ℝ)/256 < 0))).exists
  obtain ⟨k,hk,hk'⟩ := ((hs.eventually (eventually_gt_atTop (T j))).and
    (hp.eventually_const_lt positiveValue_pos)).exists
  exact ⟨T j,S k,hj,hk,hj',hk'⟩

theorem incompatible (ha : Alternates x) (hp : PositiveTail x) : False := by
  obtain ⟨T,S,q,r,_,h⟩ := ha
  have hn := (h 0 0 (fun _ => 0) (Eventually.of_forall fun _ => le_rfl)).1
  have he := (hp 0 0 (fun _ => 0) (Eventually.of_forall fun _ => le_rfl)).fst_nhds
  have hh : -(441:ℝ)/256 = positiveValue := tendsto_nhds_unique hn (he.comp r.late)
  linarith [positiveValue_pos]

end Nonlinear
