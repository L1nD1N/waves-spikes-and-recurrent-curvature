import Nonlinear
open Nonlinear BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory Set
open scoped Topology

/-! A consumer outside the project. Expose both the regularity of the launch
and the order of the quantifiers in the two different curvature tails. -/
#print Nonlinear.Exact
#print Nonlinear.Ehlers.SolutionAt
#print Nonlinear.SmoothApproach
#print Nonlinear.PhysicalRecurs
#print Nonlinear.PhysicalTail
#print Nonlinear.SpatialFocus
#print Nonlinear.Wedge.physical
#print Nonlinear.Wedge.physicalWedge
#print Nonlinear.Wedge.actualJet
#print Nonlinear.Gate.Quiet
#check Nonlinear.dense_null
#check Nonlinear.sharp_approximation
#check Nonlinear.nonlinear_alternative
#check Nonlinear.physical_alternative
#check Nonlinear.Wedge.returns_limit
#check Nonlinear.Wedge.sharp_limit
#check Nonlinear.Layer.modulation_integral
#check Nonlinear.Layer.Column.reconstruction
#check Nonlinear.Layer.Trajectory.reflection
#check Nonlinear.Layer.Trajectory.width_bound
#check Nonlinear.Layer.perturbed_law
#check Nonlinear.Joint.cancellation
#check Nonlinear.Joint.terminal_arc

example : ∀ᵐ z ∂volume, z ∈ luData → ∀ ε : ℝ,
    ∃ (x : Bianchi32.Data) (y : ℕ → Bianchi32.Data),
      x.val = z ∧ Exact x ε ∧ PhysicalRecurs x ∧
      SmoothApproach y (fun _ => ε) x ε ∧
      ∀ n, y n ≠ x ∧ Exact (y n) ε ∧ PhysicalTail (y n) := by
  filter_upwards [physical_alternative] with z hp hz ε
  obtain ⟨x, hx, hX, hR, y, _, hy, ha⟩ := hp hz
  obtain ⟨hsm, hde⟩ := ha ε (fun _ => ε) tendsto_const_nhds
  exact ⟨x,y,hx,hX ε,hR,hsm,fun n => ⟨(hy n).1,hde n,(hy n).2.2⟩⟩

example {x : Bianchi32.Data} (h : Alternates x) (ε ξ : ℝ) :
    ∀ u : ℝ, ∃ t v : ℝ, u < t ∧ t < v ∧
      (invariants x ε t ξ).1 < 0 ∧ 0 < (invariants x ε v ξ).1 :=
  h.signs ε ξ (fun _ => ξ) (Eventually.of_forall fun _ => le_rfl)
