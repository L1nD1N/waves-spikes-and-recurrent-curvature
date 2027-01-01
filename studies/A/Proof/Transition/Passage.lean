module
public import Transition.PassagePhysical
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set InteriorSeed
open scoped Matrix Real Topology

/-! # One transition, all frequencies on an interior background

The quantified radius is a joint condition on three central errors,
chosen after the window length and before the frequency or initial
column. The last conjunct treats prescribed evolutions, as needed
when the visits belong to a single orbit. -/

variable {m L ε σ : ℝ} {b : ℝ → Frame}

structure Seed (m σ : ℝ) (q : VI) : Prop where
  center : Centered m q
  rpos : 0 < q.r
  apos : 0 < q.a
  small : budget m q ≤ σ

theorem seed_exists (hm : 0 < m) (hσ : 0 < σ) : ∃ q, Seed m σ q := by
  obtain ⟨q,hq⟩ := InteriorSeed.exists_seed hm hσ
  exact ⟨q,hq.centered,hq.rpos,hq.apos,hq.budget⟩

def Realized (m L ε : ℝ) (b : ℝ → Frame) : Prop :=
  ∃ σ > 0, (∃ q, Seed m σ q) ∧
    (∀ q, Seed m σ q → ∃ A R, Window m L ε b q A R) ∧
    (∀ q A, Visit m q A → budget m q ≤ σ → Clock.Evolution L A →
      ∃ R, Window m L ε b q A R)

theorem realize (hb : Joint.Basis m b) (hε : 0 < ε) (hL : 0 ≤ L)
    (hp : Prepared m L ε b) : Realized m L ε b := by
  obtain ⟨δ,hδ,H⟩ := window_radius hb hε hL hp
  obtain ⟨s,hs,S⟩ := exists_background hb.pos hL hδ
  obtain ⟨r,hr,V⟩ := background_for_evolution hb.pos hL hδ
  have hσ := lt_min hs hr
  refine ⟨min s r,hσ,seed_exists hb.pos hσ,?_,?_⟩
  · intro q hq
    obtain ⟨A,R,h0,_,he,_,_,_,hη,hc,herr⟩ :=
      S q hq.center hq.rpos hq.apos (hq.small.trans (min_le_left _ _))
    exact ⟨A,R,H ⟨hq.center,hq.rpos,hq.apos,h0⟩ he hη hc herr⟩
  · intro q A hv hz he
    obtain ⟨_,R,_,_,hη,hc,herr⟩ := V hv (hz.trans (min_le_right _ _)) he
    exact ⟨R,H hv he hη hc herr⟩

theorem uniform_interior (hb : Joint.Basis m b) (hε : 0 < ε) :
    ∃ L₀ ≥ 0, ∀ L ≥ L₀, Realized m L ε b := by
  obtain ⟨L₀,h₀,H⟩ := prepare hb hε
  exact ⟨L₀,h₀,fun L hL => realize hb hε (h₀.trans hL) (H L hL)⟩

/-- Fixed m, qualitative uniform convergence. There are no assumptions
on a scalar basis, on the existence of solutions or on their transfer
matrices. The frame is independent of every subsequent choice. -/
theorem one_transition (hm : 0 < m) :
    ∃ b : ℝ → Frame, Joint.Basis m b ∧
      ∀ ε > (0:ℝ), ∃ L₀ ≥ 0, ∀ L ≥ L₀, Realized m L ε b := by
  obtain ⟨b,hb⟩ := Joint.exists_basis hm
  exact ⟨b,hb,fun _ hε => uniform_interior hb hε⟩

/-- Along a sequence of visits, choose lengths diverging at least
linearly and demand any prescribed positive error tolerances.
Only eventual coverage of each fixed compact window is assumed. -/
theorem along_returns {Q : ℕ → VI} {A : ℕ → ℝ → Base ℝ} {e : ℕ → ℝ}
    (hb : Joint.Basis m b) (he : ∀ n, 0 < e n)
    (hv : ∀ᶠ j in atTop, Visit m (Q j) (A j))
    (hz : Tendsto (fun j => budget m (Q j)) atTop (𝓝 0))
    (hc : ∀ D ≥ (0:ℝ), ∀ᶠ j in atTop, Clock.Evolution D (A j)) :
    ∃ (L : ℕ → ℝ) (k : ℕ → ℕ) (R : ℕ → ℝ → ℝ),
      Tendsto L atTop atTop ∧ StrictMono k ∧
      ∀ n : ℕ, (n:ℝ) ≤ L n ∧ Window m (L n) (e n) b (Q (k n)) (A (k n)) (R n) := by
  choose D hD h using fun n => prepare hb (he n)
  let L : ℕ → ℝ := fun n => max (n:ℝ) (D n)
  have hl (n : ℕ) : (n:ℝ) ≤ L n := le_max_left _ _
  have hL (n : ℕ) : 0 ≤ L n := (hD n).trans (le_max_right _ _)
  have ht := tendsto_atTop_mono hl tendsto_natCast_atTop_atTop
  choose δ hδ H using fun n => window_radius hb (he n) (hL n) (h n (L n) (le_max_right _ _))
  obtain ⟨k,R,η,hk,hk'⟩ := background_along_returns hb.pos hL hδ hv hz (fun n => hc _ (hL n))
  refine ⟨L,k,R,ht,hk,fun n => ⟨hl n,?_⟩⟩
  obtain ⟨hv',hs,_,_,hη,hc',hε⟩ := hk' n
  exact H n hv' hs hη hc' hε

end Transition.Passage
