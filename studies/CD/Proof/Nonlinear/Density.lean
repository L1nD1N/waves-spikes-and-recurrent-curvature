module
public import Nonlinear.Typical
public import Nonlinear.Trap
public import Nonlinear.Asymptotic

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Gate

/-- Resonant capture is dense in the entire four-dimensional
positive interior. No successful steering premise is required. -/
theorem sharp_dense : Dense {x : Bianchi32.Data | Quiet x.val} := by
  apply density_of_capture
  intro l r d δ cd hd hs hr i j hu hl
  have : PreconnectedSpace (Icc l r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact Trap.aim cd hd hs hr hu hl

theorem sharp_approximation (x : Bianchi32.Data) :
    ∃ y : ℕ → Bianchi32.Data, Tendsto y atTop (𝓝 x) ∧
      ∀ n, Tendsto (orbit (y n).val) atTop (𝓝 Trap.sharp) := by
  obtain ⟨y,h,ht⟩ := mem_closure_iff_seq_limit.mp (sharp_dense x)
  exact ⟨y,ht,h⟩

/-- The same basin is null in the ambient volume chart. -/
theorem dense_null :
    Dense {x : Bianchi32.Data | Quiet x.val} ∧
      volume {x | x ∈ luData ∧ Quiet x} = 0 := ⟨sharp_dense, null_basin⟩

end Nonlinear
