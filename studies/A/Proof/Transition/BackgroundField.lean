module
public import Transition.BackgroundTube
public import Transition.TiltBase
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

open Tilt

/-! Compact control for the normalized background (U,e,N,d).
The additional coordinate d is c exp(u), or identically zero if
only the first three variables are needed. All norms are sup norms. -/

abbrev Point := Vec ℝ × ℝ × ℝ × ℝ

def field (x : Point) : Point :=
  let U := x.1
  let e := x.2.1
  let N := x.2.2.1
  let d := x.2.2.2
  (unmix e (F U N), (N/2-1)*e, 2*N*(1-dot U U/4+N/4), N/2*d)

def box (M : ℝ) : Set Point :=
  closedBall (0 : Vec ℝ) (M+1) ×ˢ closedBall (0 : ℝ) (1/2) ×ˢ
    closedBall (0 : ℝ) 1 ×ˢ closedBall (0 : ℝ) 2

def reference (U : Vec ℝ) (d : ℝ) : Point := (U,0,0,d)

theorem dist_reference (x : Point) (U : Vec ℝ) (d : ℝ) :
    dist x (reference U d) =
      max ‖x.1-U‖ (max |x.2.1| (max |x.2.2.1| |x.2.2.2-d|)) := by
  simp only [reference,Prod.dist_eq]
  simp [dist_eq_norm,Real.norm_eq_abs]

theorem box_mem {x : Point} {M : ℝ} :
    x ∈ box M ↔ ‖x.1‖ ≤ M+1 ∧ |x.2.1| ≤ 1/2 ∧ |x.2.2.1| ≤ 1 ∧ |x.2.2.2| ≤ 2 := by
  simp [box,mem_closedBall,Real.norm_eq_abs]

theorem tube_subset {M d : ℝ} {U : Vec ℝ} (hM : ‖U‖ ≤ M) (hd : |d| ≤ 1) :
    ball (reference U d) (1/2) ⊆ box M := by
  intro x hx
  rw [mem_ball,dist_reference,max_lt_iff,max_lt_iff,max_lt_iff] at hx
  rw [box_mem]
  refine ⟨?_,hx.2.1.le,?_,?_⟩
  · linarith [norm_le_norm_sub_add x.1 U,hx.1]
  · linarith [hx.2.2.1]
  · linarith [abs_sub_abs_le_abs_sub (x.2.2.2) d,hx.2.2.2]

theorem tilt_margin {e : ℝ} (he : |e| ≤ 1/2) : 3/4 ≤ 1-e^2 := by
  nlinarith [abs_nonneg e,sq_abs e]

theorem field_smooth {x : Point} (hx : |x.2.1| ≤ 1/2) :
    ContDiffAt ℝ 1 field x := by
  have hn : 1 - x.2.1 ^ 2 ≠ 0 := by linarith [tilt_margin hx]
  apply (contDiffAt_prod_iff _).mpr
  constructor
  · rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [field,unmix,mix,J,F] <;> fun_prop (disch := assumption)
  · simp only [Function.comp_def,field,dot]
    fun_prop

theorem box_lipschitz (M : ℝ) : ∃ K : ℝ≥0, LipschitzOnWith K field (box M) := by
  have hc : ContDiffOn ℝ 1 field (box M) :=
    fun x hx => (field_smooth (box_mem.mp hx).2.1).contDiffWithinAt
  apply hc.exists_lipschitzOnWith one_ne_zero
  · exact (convex_closedBall ..).prod ((convex_closedBall ..).prod
      ((convex_closedBall ..).prod (convex_closedBall ..)))
  · exact (isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod
      ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))

end Transition.Background
