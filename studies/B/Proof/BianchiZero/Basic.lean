module
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The real, signed state space and its polynomial projection

The trace constraint is solved by setting Σ₂ = -x-z. Time increases toward
the past. We retain all sign copies. -/
noncomputable section
namespace BianchiZero

def energy (x z v w d : ℝ) : ℝ := 1 - (x^2 + x*z + z^2)/3 - v - w - d

def curv (x z v w d : ℝ) : ℝ :=
  8*d^2 - 6*d*v + 17*d*w - 19*d*x^2/2 + 11*d*x*z/2 - 2*d*z - 7*d -
  3*v*x + 3*v*z + 12*w^2 - 10*w*x^2 + w*x + 2*w - x^3 + 3*x + 2

def fx (x v w d : ℝ) : ℝ := 2*(w+d)*x - 6*v + 8*w
def fz (x z v w d : ℝ) : ℝ := 2*(w+d)*z + 6*energy x z v w d - 4*w - 3*d
def fv (x z v w d : ℝ) : ℝ := 2*(2*(w+d)+2*x+z)*v + 4*x*d
def fw (x w d : ℝ) : ℝ := -4*(1-w-d+x)*w - 3*x*d
def fd (z w d : ℝ) : ℝ := 2*(-2+2*(w+d)+z)*d

structure Motion (x z v w d : ℝ → ℝ) : Prop where
  dx : ∀ s, HasDerivAt x (fx (x s) (v s) (w s) (d s)) s
  dz : ∀ s, HasDerivAt z (fz (x s) (z s) (v s) (w s) (d s)) s
  dv : ∀ s, HasDerivAt v (fv (x s) (z s) (v s) (w s) (d s)) s
  dw : ∀ s, HasDerivAt w (fw (x s) (w s) (d s)) s
  dd : ∀ s, HasDerivAt d (fd (z s) (w s) (d s)) s
  hv : ∀ s, 0 ≤ v s
  hw : ∀ s, 0 ≤ w s
  hd : ∀ s, 0 ≤ d s
  hu : ∀ s, 0 ≤ energy (x s) (z s) (v s) (w s) (d s)
  rel : ∀ s, 4*v s*w s = x s^2*d s

/-- Bianchi I, plane wave (including its Taub limit), Robinson–Trautman. -/
def Listed (x z v w d : ℝ) : Prop :=
  (d = 0 ∧ w = 0 ∧ (2-x)*(x+1)^2 + 3*v*(z-x) = 0) ∨
  (-1 ≤ x ∧ x ≤ 0 ∧ 2*z = 3-x ∧ 4*d = (1+x)^2 ∧
   4*w = -x*(1+x) ∧ v = w) ∨
  (x = 0 ∧ 3*z = 2 ∧ v = 0 ∧ w = 0 ∧ 3*d = 2)

end BianchiZero
