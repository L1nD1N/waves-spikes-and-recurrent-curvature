module

public import Nonlinear.LayerAngle
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruction on a finite interval. The mismatch between the
unit direction and the auxiliary column obeys a signed balance. This
avoids any restriction on the sign of X after the initial time. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Set

namespace Point
variable (p : Point) (a b : ℝ)

/-- The two components of the mismatch are a left projection times 2. -/
def D := (1 - p.cosθ) * a - p.sinθ * b
def C := p.sinθ * a - (1 + p.cosθ) * b
def deviation := (1 - p.cosθ) * a^2 + (1 + p.cosθ) * b^2 - 2 * p.sinθ * a * b

theorem squares (hr : 0 < p.R) : p.C a b ^ 2 + p.D a b ^ 2 = 2 * p.deviation a b := by
  rw [C, D, deviation]
  linear_combination (a^2 + b^2) * p.unit hr

theorem deviation_nonneg (hr : 0 < p.R) : 0 ≤ p.deviation a b := by
  linarith [p.squares a b hr, sq_nonneg (p.C a b), sq_nonneg (p.D a b)]

theorem initial (hr : 0 < p.R) (hx : p.R + p.X ≠ 0) :
    p.deviation 1 (p.W / (p.R + p.X)) = 0 := by
  rw [deviation, cosθ, sinθ]
  field_simp
  linear_combination p.radius_sq

theorem recover (hr : 0 < p.R) (ha : a ≠ 0) (h : p.deviation a b = 0) :
    p.X = p.R * ((1 - (b/a)^2) / (1 + (b/a)^2)) ∧
    p.W = p.R * (2 * (b/a) / (1 + (b/a)^2)) := by
  have he := p.squares a b hr
  rw [h] at he
  have hc : p.C a b = 0 := by nlinarith [sq_nonneg (p.D a b)]
  have hd : p.D a b = 0 := by nlinarith [sq_nonneg (p.C a b)]
  rw [C] at hc
  rw [D] at hd
  have hp : 0 < 1 + (b / a)^2 := by linarith [sq_nonneg (b / a)]
  constructor
  · rw [← p.x_eq hr]
    congr 1
    apply (eq_div_iff hp.ne').mpr
    field_simp
    linear_combination -a * hd - b * hc
  · rw [← p.w_eq hr]
    congr 1
    apply (eq_div_iff hp.ne').mpr
    field_simp
    linear_combination a * hc - b * hd

end Point

def mismatch (p : ℝ → Point) (Γ a d : ℝ → ℝ) (s : ℝ) :=
  exp (-2 * Γ s) * (p s).deviation (a s) (second Γ d s)

namespace Column
variable {p : ℝ → Point} {Γ a d : ℝ → ℝ} {t : ℝ}

theorem deviation_rate (l : Column p Γ a d t) (j : Jet p t) (hr : 0 < (p t).R) :
    HasDerivAt (fun s => (p s).deviation (a s) (second Γ d s))
      ((p t).R * (p t).C (a t) (second Γ d t) ^ 2) t := by
  have dx := j.cosine hr
  have dw := j.sine hr
  have da : HasDerivAt a (-(p t).angular * second Γ d t / 2) t :=
    l.left.congr_deriv (by rw [second]; ring)
  have db := l.second_rate
  apply ((((dx.const_sub 1).fun_mul (da.pow 2)).fun_add
    ((dx.const_add 1).fun_mul (db.pow 2))).fun_sub
      (((dw.const_mul 2).fun_mul da).fun_mul db)).congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  generalize p t = q at *
  rw [← q.w_eq hr, Point.C]
  linear_combination -q.R * second Γ d t ^ 2 * q.unit hr

theorem mismatch_rate (l : Column p Γ a d t) (j : Jet p t) (hr : 0 < (p t).R) :
    HasDerivAt (mismatch p Γ a d)
      (-(p t).R * exp (-2 * Γ t) * (p t).D (a t) (second Γ d t) ^ 2) t := by
  apply ((l.gamma.const_mul (-2)).exp.fun_mul (l.deviation_rate j hr)).congr_deriv
  linear_combination (p t).R * exp (-2 * Γ t) * (p t).squares (a t) (second Γ d t) hr

/-- Only the endpoint needs a nonzero first component to form the ratio.
The column may pass through the other chart inside the interval. -/
theorem reconstruction {s : ℝ} (hst : s ≤ t)
    (jets : ∀ u ∈ Icc s t, Jet p u)
    (cols : ∀ u ∈ Icc s t, Column p Γ a d u)
    (pos : ∀ u ∈ Icc s t, 0 < (p u).R)
    (hX : (p s).R + (p s).X ≠ 0)
    (hΓ : Γ s = 0) (ha : a s = 1) (hd : d s = (p s).W / ((p s).R + (p s).X))
    (ht : a t ≠ 0) :
    (p t).X = (p t).R * ((1 - profile Γ a d t ^ 2) / (1 + profile Γ a d t ^ 2)) ∧
    (p t).W = (p t).R * (2 * profile Γ a d t / (1 + profile Γ a d t ^ 2)) := by
  have der := fun u hu => (cols u hu).mismatch_rate (jets u hu) (pos u hu)
  have anti : AntitoneOn (mismatch p Γ a d) (Icc s t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc s t)
      (fun u hu => (der u hu).continuousAt.continuousWithinAt)
      (fun u hu => (der u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    rw [(der u (interior_subset hu)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pos u (interior_subset hu)).le)
        (exp_pos _).le) (sq_nonneg _)
  have hs := left_mem_Icc.mpr hst
  have hu := right_mem_Icc.mpr hst
  have init : mismatch p Γ a d s = 0 := by
    rw [mismatch, ha, second, hΓ, hd, exp_zero, one_mul, (p s).initial (pos s hs) hX, mul_zero]
  have h := anti hs hu hst
  rw [init, mismatch] at h
  have zero := le_antisymm (le_of_not_gt fun hp => h.not_gt (mul_pos (exp_pos _) hp))
    ((p t).deviation_nonneg _ _ (pos t hu))
  have eq : profile Γ a d t = second Γ d t / a t := by rw [profile, seed, second, mul_div_assoc]
  rw [eq]
  exact (p t).recover _ _ (pos t hu) ht zero

end Column
end Nonlinear.Layer
