module
public import Repeated.Augmented

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiAttractor Filter MeasureTheory Set

/-- A common sequence of transverse curvature returns, a common initial
perturbation, and simultaneous growth of the two measurement systems
and the augmented state. The null set of inputs may depend on the
chosen initial time and group frequency. -/
theorem repeated_instability :
    ∀ᵐ x ∂volume, x ∈ luData →
      IntegrableOn (fun t => orbit x t 5) (Ici (0:ℝ)) volume ∧
      ∃ T q, Returns x T q ∧
        (∀ᶠ j in atTop, Good (orbit x (T j)) ∧ (bg (orbit x (T j))).U 3 ≠ 0) ∧
        ∀ k : ℝ, k ≠ 0 → ∀ s : ℝ, ∀ᵐ v : Wave ∂volume,
          ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧ Signals x k T m ∧
            Grows T (fun j => ‖(state x (T j)).augment (freq k) (m (T j))‖) := by
  filter_upwards [returns, horizon] with x hx h hx'
  obtain ⟨T,q,r⟩ := hx hx'
  exact ⟨h r.positive, T,q,r,r.regular,fun _ hk s => r.augmented hk s⟩

end Repeated
