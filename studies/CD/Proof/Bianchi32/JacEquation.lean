module
public import Bianchi32.JacBase
public import Bianchi32.JacEstimate

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology

/-! The exact ratio flow solves the smooth equation on all four-dimensional
data, including both signs of the last coordinate. -/

theorem spread_zero : spread 0 = id := by
  funext y i
  fin_cases i <;> simp [spread]

theorem deriv_flow (y : Vec) (t : ℝ) :
    HasDerivAt (fun s => flow s y) (lifted 0 (flow t y)) t := by
  have h0 : orbit y 0 = point 0 y := by rw [orbit_zero,point,spread_zero]; rfl
  obtain ⟨f,_,hd,he⟩ := lift_path (orbit_path y) h0
  have h : (fun s => flow s y) = f := by
    funext s
    rw [flow,←he s,point,ratios_stateOf,spread_zero]
    rfl
  subst f
  exact hd t

theorem smooth_lifted (m : ℕ) : ContDiff ℝ ⊤ (lifted m) := by
  have hd : ContDiff ℝ ⊤ (BianchiAttractor.drift m) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [BianchiAttractor.drift] <;> fun_prop
  have hp : ContDiff ℝ ⊤ (bend m) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [bend,lead] <;> fun_prop
  exact hd.add ((amp_smooth m).smul hp)

end Bianchi32
