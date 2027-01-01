module

public import Nonlinear.LayerBase
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Angular modulation in the normalized (X,W) plane. The unit direction
equations avoid branches of the complex argument. The auxiliary column
is specified by a linear system containing the full angular error. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real

namespace Point
variable (p : Point)

def cosθ := p.X / p.R
def sinθ := p.W / p.R

theorem unit (hr : 0 < p.R) : p.cosθ^2 + p.sinθ^2 = 1 := by
  rw [cosθ, sinθ, div_pow, div_pow, ← add_div, ← radius_sq, div_self (pow_ne_zero _ hr.ne')]

theorem x_eq (hr : 0 < p.R) : p.R * p.cosθ = p.X := mul_div_cancel₀ _ hr.ne'
theorem w_eq (hr : 0 < p.R) : p.R * p.sinθ = p.W := mul_div_cancel₀ _ hr.ne'

end Point

namespace Jet
variable {p : ℝ → Point} {t : ℝ} (j : Jet p t) (hr : 0 < (p t).R)
include j hr

theorem cosine :
    HasDerivAt (fun s => (p s).cosθ) (-(p t).sinθ * ((p t).W + (p t).angular)) t := by
  apply (j.X.fun_div (j.radius hr) hr.ne').congr_deriv
  generalize p t = q at *
  rw [Point.sinθ, Point.radial, Point.angular]
  field_simp
  linear_combination 2 * q.F₁ * q.radius_sq

theorem sine :
    HasDerivAt (fun s => (p s).sinθ) ((p t).cosθ * ((p t).W + (p t).angular)) t := by
  apply (j.W.fun_div (j.radius hr) hr.ne').congr_deriv
  generalize p t = q at *
  rw [Point.cosθ, Point.radial, Point.angular]
  field_simp
  linear_combination 2 * q.F₂ * q.radius_sq

/-- The oriented angular velocity is the signed determinant of the
unit vector and its derivative. No choice of angular branch occurs. -/
theorem angle :
    (p t).cosθ * deriv (fun s => (p s).sinθ) t -
      (p t).sinθ * deriv (fun s => (p s).cosθ) t = (p t).W + (p t).angular := by
  rw [(j.sine hr).deriv, (j.cosine hr).deriv]
  linear_combination ((p t).W + (p t).angular) * (p t).unit hr

end Jet

/-- The hypotheses on an auxiliary column and an integrated radius at one
time. These are linear equations for a,d once Γ is prescribed. -/
structure Column (p : ℝ → Point) (Γ a d : ℝ → ℝ) (t : ℝ) : Prop where
  gamma : HasDerivAt Γ (p t).R t
  left : HasDerivAt a (-(p t).angular * exp (Γ t) * d t / 2) t
  right : HasDerivAt d ((p t).angular * exp (-Γ t) * a t / 2) t

def seed (a d : ℝ → ℝ) (s : ℝ) := d s / a s
def profile (Γ a d : ℝ → ℝ) (s : ℝ) := exp (Γ s) * seed a d s
def second (Γ d : ℝ → ℝ) (s : ℝ) := exp (Γ s) * d s

namespace Column
variable {p : ℝ → Point} {Γ a d : ℝ → ℝ} {t : ℝ} (l : Column p Γ a d t)
include l

theorem seed_rate (ha : a t ≠ 0) : HasDerivAt (seed a d)
    ((p t).angular / 2 * (exp (-Γ t) + exp (Γ t) * seed a d t ^ 2)) t := by
  apply (l.right.fun_div l.left ha).congr_deriv
  rw [seed]
  field_simp
  ring

theorem second_rate : HasDerivAt (second Γ d)
    ((p t).R * second Γ d t + (p t).angular * a t / 2) t := by
  apply (l.gamma.exp.fun_mul l.right).congr_deriv
  rw [second, exp_neg]
  field_simp

theorem riccati (ha : a t ≠ 0) : HasDerivAt (profile Γ a d)
    ((p t).R * profile Γ a d t + (p t).angular * (1 + profile Γ a d t ^ 2) / 2) t := by
  apply (l.gamma.exp.fun_mul (l.seed_rate ha)).congr_deriv
  rw [profile, exp_neg]
  field_simp

end Column
end Nonlinear.Layer
