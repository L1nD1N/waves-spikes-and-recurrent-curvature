module
public import Transition.ExistBackground
public import Transition.InteriorSeedReturn
public import Transition.CutGain
public import Transition.Counterfactual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Interior
open Filter Set Tilt Gain PhysicalGain
open scoped Topology Real

/-! A choice of central error that simultaneously controls the matching,
the small input pivot and the four-component propagation. All statements
below concern normalized background and constrained perturbation equations. -/

def tolerance (L : ℝ) :=
  Real.exp (-7 * L - ((Background.K (3/2) : ℝ)+1) * (L+2)) / 34

theorem tolerance_pos (L : ℝ) : 0 < tolerance L := by
  unfold tolerance
  positivity

theorem exact_loss (L : ℝ) :
    centerLoss L (tolerance L) = (1/2) * Real.exp (-7*L) := by
  unfold centerLoss tolerance
  have H (X : ℝ) : 17 * (Real.exp (-7 * L - X) / 34) * Real.exp X =
      (1/2) * Real.exp (-7 * L) := by
    calc
      _ = (1/2) * (Real.exp (-7 * L - X) * Real.exp X) := by ring
      _ = _ := by rw [← Real.exp_add, sub_add_cancel]
  exact H _

theorem small_loss {L : ℝ} (hL : 0 ≤ L) : centerLoss L (tolerance L) ≤ 1/2 := by
  rw [exact_loss]
  exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

theorem loss_tends {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) :
    Tendsto (fun n => centerLoss (L n) (tolerance (L n)) * Real.exp (6*L n))
      atTop (𝓝 0) := by
  have hh := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hl).const_mul ((1:ℝ)/2)
  rw [mul_zero] at hh
  refine hh.congr (fun n => ?_)
  rw [exact_loss, mul_assoc, ← Real.exp_add, show -7*L n+6*L n = -L n by ring]
  rfl

/-- A nonzero-twist center on the two vacuum constraints, and an
evolution in the tilted time with its matched radius. -/
structure Window (L : ℝ) (q : VI) (a : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop where
  length : 0 ≤ L
  seed : InteriorSeed.Candidate (3/2) (tolerance L) q
  center : a 0 = q.base 1
  fixed : ∀ u, (a u).h = (q.base 1).h
  data : Center L (tolerance L) a R

theorem exists_window {L : ℝ} (hL : 0 ≤ L) :
    ∃ (q : VI) (a : ℝ → Base ℝ) (R : ℝ → ℝ), Window L q a R := by
  obtain ⟨q,hq⟩ := InteriorSeed.exists_three_halves (tolerance_pos L)
  have hn : 8 + 4*(3/2 : ℝ)^2 = 17 := by norm_num
  obtain ⟨a,R,h0,hf,he,hr,hi,hd,_⟩ := Clock.exists_of_center_sharp
    (M := 3/2) (m := 3/2) (q.base 1) (by norm_num) hL
    hq.shear hq.tilt hq.twist hq.speed (by rw [hn]; exact small_loss hL)
  refine ⟨q,a,R,hL,hq,h0,hf,he,hr,hi,hd,?_,?_,?_,?_⟩
  · rw [h0]; exact hq.shear
  · rw [h0]; exact hq.tilt
  · rw [h0]; exact hq.twist
  · rw [h0]; exact hq.speed

def Entry (L : ℝ) (a : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop :=
  let α := Clock.matched L a R (-L)
  let b := α.toComplex
  let ω := freq (kappa L)
  let m := b.lift ω (CutGain.input α L).ofLp
  let y := b.augment ω m
  b.U 3 ≠ 0 ∧ b.pivot ≠ 0 ∧ b.lin ω m = 0 ∧ b.Admissible ω y ∧
    y = b.fromCoords ω (CutGain.cut L) ∧ b.coords y = CutGain.cut L

def output (L : ℝ) (a : ℝ → Base ℝ) (R : ℝ → ℝ) (U : ℝ → Op) :=
  crest a L (U 0 (CutGain.input (Clock.matched L a R (-L)) L))

end Transition.Interior
