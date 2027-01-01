module
public import Bianchi32.JacBase
public import Bianchi32.LogWalls

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32

/-- Sign-independent distance in the unstable direction of the resonant
curvature trajectory. Only used away from the zero of H. -/
def score (q : State) := (4 + hh q ^ 2) * (ss q / hh q) - 4

/-- Auxiliary open entrance conditions. -/
def Ready (δ : ℝ) (q : State) : Prop :=
  hh q ≠ 0 ∧ Bsq q + q 2 ^ 2 < 1 / 100 ∧ 9 / 10 + 10 * Bsq q < zz q ∧
  100 * Bsq q < δ * ee q

def sharp : State := ![0, Real.sqrt 3, 0, 0, 0, 0]

end Nonlinear.Trap
