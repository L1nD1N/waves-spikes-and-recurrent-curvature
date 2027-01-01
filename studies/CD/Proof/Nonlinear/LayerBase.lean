module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact balances along a fixed spatial label of the areal vacuum system.
The hypotheses are time derivatives at one event, with spatial derivatives
retained as input. They impose no velocity-dominated approximation. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

/-- State and the two spatial derivatives entering the X and W equations.
The time variable is elapsed negative log area. -/
structure Point where
  X : ℝ
  Y : ℝ
  Z : ℝ
  W : ℝ
  N : ℝ
  c : ℝ
  dxY : ℝ
  dxZ : ℝ

namespace Point
variable (p : Point)

def R := Real.sqrt (p.X^2 + p.W^2)
def F₁ := p.Y^2 + p.c * p.dxZ
def F₂ := p.c * p.dxY - p.Z * p.Y
def loss := (p.Y^2 + p.Z^2) / 2
def radial := (p.X * p.F₁ + p.W * p.F₂) / p.R
def angular := (p.X * p.F₂ - p.W * p.F₁) / p.R^2
def H := p.R + (4 + p.N) / p.R
def drift := (1 - (4 + p.N) / p.R^2) * p.radial - p.N / p.R * p.loss

theorem radius_sq : p.R^2 = p.X^2 + p.W^2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The nonzero-twist region with nonvanishing radius. -/
structure Interior : Prop where
  radius : 0 < p.R
  twist : 0 < p.N

end Point

/-- Four equations of the nonlinear system at a single label. The remaining
two field equations enter the estimates on the errors, outside this definition. -/
structure Jet (p : ℝ → Point) (t : ℝ) : Prop where
  x : HasDerivAt (fun s => (p s).X)
    ((p t).c * (p t).dxZ + (p t).N / 2 * (p t).X + (p t).Y^2 - (p t).W^2) t
  w : HasDerivAt (fun s => (p s).W)
    ((p t).c * (p t).dxY + ((p t).N / 2 + (p t).X) * (p t).W - (p t).Z * (p t).Y) t
  n : HasDerivAt (fun s => (p s).N)
    ((2 - ((p t).X^2 + (p t).Y^2 + (p t).Z^2 + (p t).W^2) / 2 +
      (p t).N / 2) * (p t).N) t
  c : HasDerivAt (fun s => (p s).c) (((p t).N / 2 - 1) * (p t).c) t

namespace Jet
variable {p : ℝ → Point} {t : ℝ} (j : Jet p t)
include j

theorem X : HasDerivAt (fun s => (p s).X)
    ((p t).N / 2 * (p t).X - (p t).W^2 + (p t).F₁) t := by
  apply j.x.congr_deriv
  unfold Point.F₁
  ring

theorem W : HasDerivAt (fun s => (p s).W)
    (((p t).N / 2 + (p t).X) * (p t).W + (p t).F₂) t := by
  apply j.w.congr_deriv
  unfold Point.F₂
  ring

theorem N : HasDerivAt (fun s => (p s).N)
    ((2 - (p t).R^2 / 2 + (p t).N / 2 - (p t).loss) * (p t).N) t := by
  apply j.n.congr_deriv
  rw [Point.radius_sq, Point.loss]
  ring

theorem radius (hr : 0 < (p t).R) :
    HasDerivAt (fun s => (p s).R)
      ((p t).N * (p t).R / 2 + (p t).radial) t := by
  have hp : (p t).X^2 + (p t).W^2 ≠ 0 := by
    rw [← Point.radius_sq]
    exact pow_ne_zero _ hr.ne'
  apply (((j.X.pow 2).fun_add (j.W.pow 2)).sqrt hp).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize p t = q at *
  change (_ + _) / (2 * q.R) = _
  rw [Point.radial]
  field_simp
  linear_combination -q.N * q.radius_sq

/-- The radial invariant changes only through the three error terms. -/
theorem invariant (hr : 0 < (p t).R) :
    HasDerivAt (fun s => (p s).H) (p t).drift t := by
  have dr := j.radius hr
  apply (dr.fun_add ((j.N.const_add 4).fun_div dr hr.ne')).congr_deriv
  generalize p t = q at *
  rw [Point.drift]
  field_simp
  ring

theorem log_twist (hn : 0 < (p t).N) :
    HasDerivAt (fun s => Real.log (p s).N)
      (2 - (p t).R^2 / 2 + (p t).N / 2 - (p t).loss) t :=
  (j.N.log hn.ne').congr_deriv (mul_div_cancel_right₀ _ hn.ne')

/-- The logarithm of c exp(t)/R only sees the radial error. -/
theorem speed_ratio (hr : 0 < (p t).R) (hc : 0 < (p t).c) :
    HasDerivAt (fun s => Real.log (p s).c + s - Real.log (p s).R)
      (-(p t).radial / (p t).R) t := by
  apply (((j.c.log hc.ne').fun_add (hasDerivAt_id' t)).fun_sub
    ((j.radius hr).log hr.ne')).congr_deriv
  generalize p t = q at *
  field_simp
  ring

end Jet
end Nonlinear.Layer
