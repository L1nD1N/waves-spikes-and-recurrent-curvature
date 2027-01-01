module

public import Nonlinear.LayerRoots
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Two exact scalar balances for the gradient normalization. The inputs
are the integrated radius and the actual moving root functions. Their
sources vanish for a fixed pair of roots and zero radial error. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real

def projection (q r Γ : ℝ → ℝ) (s t : ℝ) :=
  exp (q t * (Γ t - Γ s) / 2 - 2 * (t - s)) * (q t / r t - 1)

def source (q dq r f G τ : ℝ) :=
  exp (q * G / 2 - 2 * τ) * (dq * (1/r + G/2 * (q/r - 1)) - q * f / r^2)

theorem projection_rate {q r Γ : ℝ → ℝ} {M t dq f : ℝ} (s : ℝ)
    (hr : 0 < r t) (h : q t * M = 4)
    (dr : HasDerivAt r (r t * (r t - q t) * (M - r t) / 2 + f) t)
    (dΓ : HasDerivAt Γ (r t) t) (d : HasDerivAt q dq t) :
    HasDerivAt (projection q r Γ s) (source (q t) dq (r t) f (Γ t - Γ s) (t - s)) t := by
  have dl := (((d.fun_mul (dΓ.sub_const (Γ s))).div_const 2).fun_sub
    (((hasDerivAt_id' t).sub_const s).const_mul 2))
  apply (dl.exp.fun_mul ((d.fun_div dr hr.ne').sub_const 1)).congr_deriv
  rw [source, mul_assoc (exp _), ← mul_add]
  congr 1
  field_simp
  linear_combination r t * (q t - r t) * h

namespace Jet

variable {p : ℝ → Point} {Γ : ℝ → ℝ} {t : ℝ}
    (j : Jet p t) (h : (p t).Interior) (dΓ : HasDerivAt Γ (p t).R t)
include j h dΓ

theorem projection_lower (s : ℝ) :
    HasDerivAt (projection (fun u => (p u).m) (fun u => (p u).R) Γ s)
      (source (p t).m (p t).dm (p t).R (p t).radial (Γ t - Γ s) (t - s)) t := by
  refine projection_rate s h.radius h.product ?_ dΓ (j.lower_root h)
  apply (j.radius h.radius).congr_deriv
  rw [h.factor]
  ring

theorem projection_upper (s : ℝ) :
    HasDerivAt (projection (fun u => (p u).M) (fun u => (p u).R) Γ s)
      (source (p t).M (p t).dM (p t).R (p t).radial (Γ t - Γ s) (t - s)) t := by
  refine projection_rate (M := (p t).m) s h.radius ((mul_comm _ _).trans h.product)
    ?_ dΓ (j.upper_root h)
  apply (j.radius h.radius).congr_deriv
  rw [h.factor]
  ring

end Jet
end Nonlinear.Layer
