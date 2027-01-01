module
public import Nonlinear.TrapCapture
public import Nonlinear.TrapLimit

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

/-- A continuous incident family crossing the two barriers has an actual
interior orbit asymptotic to the resonant Kasner point. -/
theorem aim {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    {d : I → Data} {δ : ℝ} (cd : Continuous d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 5)
    (ready : ∀ i, Ready δ (orbit (d i).val 0)) {i j : I}
    (upper : δ ≤ score (orbit (d i).val 0))
    (lower : score (orbit (d j).val 0) ≤ -δ) :
    ∃ k, Tendsto (orbit (d k).val) atTop (𝓝 sharp) := by
  obtain ⟨k,hk⟩ := shoot cd hδ hsmall ready upper lower
  exact ⟨k,limit_sharp hsmall hk⟩

end Nonlinear.Trap
