module
public import Transition.PassageUniform
public import Transition.PassageBackground
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set
open scoped Matrix Real Topology

/-! Composition with the reference scattering law. Every estimate
uses the same radius for all positive frequencies. -/

variable {m L ε : ℝ} {b : ℝ → Frame}

def Measured (m κ L ε : ℝ) (b : ℝ → Frame) (a d : Base ℝ) (P : Uniform.Op) : Prop :=
  (∀ i j, ‖(weight m κ)^2 • (transfer m κ L b a d P (basis j) i -
    (columns (kasner m κ) i j : ℂ))‖ < ε) ∧
  (κ ≤ 1 → ∀ i j, ‖scaledTransfer m κ L b a d P (basis j) i -
    (Joint.law m b (zin κ L) i j : ℂ)‖ < ε)

def Prepared (m L ε : ℝ) (b : ℝ → Frame) : Prop :=
  ∀ κ : ℝ, 0 < κ → Joint.Small (ε/2) (Joint.error m b κ L) ∧
    (κ ≤ 1 → Joint.Small (ε/2) (Joint.scaledAt m b κ L - Joint.law m b (zin κ L)))

theorem prepare (hb : Joint.Basis m b) (hε : 0 < ε) :
    ∃ L₀ ≥ 0, ∀ L ≥ L₀, Prepared m L ε b := by
  obtain ⟨s,hs⟩ := Joint.uniform_weighted hb (half_pos hε)
  obtain ⟨r,hr⟩ := Joint.uniform_crossover hb (half_pos hε)
  refine ⟨max 0 (max s r),le_max_left _ _,fun L hL κ hk => ?_⟩
  have H := le_trans (le_max_right _ _) hL
  exact ⟨hs L (le_trans (le_max_left _ _) H) κ hk,
    fun h => hr L (le_trans (le_max_right _ _) H) κ ⟨hk,h⟩⟩

theorem Accurate.measured {x : Trial}
    (h : Accurate m L (ε/2) b x) (hκ : 0 < x.k)
    (hp : Prepared m L ε b) :
    Measured m x.k L ε b (cut L x (-L)) (cut L x L) (x.P L) := by
  obtain ⟨hw,hs⟩ := hp x.k hκ
  constructor
  · intro i j
    have H := h.2.2.1 i j
    rw [weightedDiff,Pi.smul_apply,Pi.sub_apply,col_apply] at H
    exact weighted_triangle H (hw i j)
  · intro hk i j
    have H := h.2.2.2 hk i j
    rw [scaledDiff,Pi.sub_apply,col_apply] at H
    exact real_triangle H (hs hk i j)

/-- Radius chosen after the cut, but before the background or the frequency. -/
theorem prepared_radius (hb : Joint.Basis m b) (hε : 0 < ε) (hL : 0 ≤ L)
    (hp : Prepared m L ε b) :
    ∃ δ > 0, ∀ x : Trial, Fits m L x → x.η ≤ δ →
      Pivots (cut L x (-L)) ∧ Pivots (cut L x L) ∧
      Measured m x.k L ε b (cut L x (-L)) (cut L x L) (x.P L) := by
  obtain ⟨δ,hδ,H⟩ := uniform_cuts hb hL (half_pos hε)
  refine ⟨δ,hδ,fun x hx he => ?_⟩
  have h := H x hx he
  exact ⟨h.1,h.2.1,h.measured hx.pos hp⟩

end Transition.Passage
