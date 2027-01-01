module
public import Bianchi51.Main

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi51

def target : ℝ := 2 + Real.sqrt 3

/-- On the spin cone, the first six planes cut out twelve quadratic
directions. The last four include tangencies to any wall and the extra
rational direction of slope -2 that they can reach. -/
def BanPlane (v : W) : Prop :=
  v.m + 2*v.u = 0 ∨ v.m - v.u = 0 ∨ v.m - v.u - 2*v.v = 0 ∨
  2*v.m + v.u + 2*v.v = 0 ∨ 2*v.m + v.u = 0 ∨ v.m - 2*v.u - 2*v.v = 0 ∨
  v.m = 0 ∨ v.u = 0 ∨ v.v = 0 ∨ v.m + v.u = 0

def Ban (v : W) : Prop := (∃ x y : ℝ, v = spin x y) ∧ BanPlane v

end Nonlinear.Gate
