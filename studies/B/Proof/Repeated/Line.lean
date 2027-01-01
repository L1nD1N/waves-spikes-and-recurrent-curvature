module

public import Repeated.Jets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section

namespace Repeated

open Transition.Tilt BianchiAttractor

/-! The derivative of the moving gauge line in past Hubble time.
Differentiate the implicit relation B + e J B = F before solving for B'. -/

variable {t : ℝ} {a : ℝ → Base ℂ} {r : ℂ}

private theorem perm_deriv {v : ℝ → Wave} {v' : Wave} (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => J (v s)) (J v') t := by
  have hw := hasDerivAt_pi.mp hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hw 2
  · exact hw 3
  · exact hw 0
  · exact hw 1

private theorem source_deriv
    (hu : HasDerivAt (fun s => (a s).U) (r • (a t).B) t)
    (hn : HasDerivAt (fun s => (a s).N) (r * (2 * (a t).N * (a t).M)) t) :
    HasDerivAt (fun s => F (a s).U (a s).N)
      (r • (Fu (a t).U (a t).N (a t).B + ((a t).N * (a t).M) • (a t).U)) t := by
  have u := hasDerivAt_pi.mp hu
  have n := hn.div_const 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((n.fun_mul (u 0)).fun_add ((u 1).pow 2)).fun_sub ((u 3).pow 2)).congr_deriv
    simp [Fu, Matrix.vecHead, Matrix.vecTail]
    ring
  · apply ((((n.sub_const 1).fun_sub (u 0)).fun_mul (u 1)).fun_add
      ((u 2).fun_mul (u 3))).congr_deriv
    simp [Fu, Matrix.vecHead, Matrix.vecTail]
    ring
  · apply ((n.sub_const 1).fun_mul (u 2)).congr_deriv
    simp [Fu, Matrix.vecHead, Matrix.vecTail]
    ring
  · apply (((n.fun_add (u 0)).fun_mul (u 3)).fun_sub ((u 2).fun_mul (u 1))).congr_deriv
    simp [Fu, Matrix.vecHead, Matrix.vecTail]
    ring

private theorem accel_deriv
    (hu : HasDerivAt (fun s => (a s).U) (r • (a t).B) t)
    (hn : HasDerivAt (fun s => (a s).N) (r * (2 * (a t).N * (a t).M)) t)
    (de : HasDerivAt (fun s => (a s).e) (r * ((a t).e * (a t).lam)) t)
    (he : 1 - (a t).e^2 ≠ 0) :
    HasDerivAt (fun s => (a s).B) (r • (a t).Bdot) t := by
  have hf := source_deriv hu hn
  have hg := (de.pow 2).const_sub 1
  have hb : DifferentiableAt ℝ (fun s => (a s).B) t :=
    (hg.differentiableAt.inv he).smul
      (hf.fun_add (de.neg.smul (perm_deriv hf))).differentiableAt
  have db := hb.hasDerivAt
  let v := deriv (fun s => (a s).B) t
  have h : HasDerivAt (fun s => F (a s).U (a s).N)
      (mix (a t).e v + (r * ((a t).e * (a t).lam)) • J (a t).B) t := by
    refine ((db.fun_add (de.smul (perm_deriv db))).congr_deriv
      (add_assoc _ _ _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually_ne he] with s hs
    exact ((a s).mix_B hs).symm
  have hm := eq_sub_of_add_eq (h.unique hf)
  apply db.congr_deriv
  rw [Base.Bdot, ← unmix_smul, smul_sub, smul_smul, ← hm]
  exact (unmix_mix v (a t).e he).symm

private theorem mass_deriv
    (hu : HasDerivAt (fun s => (a s).U) (r • (a t).B) t)
    (hn : HasDerivAt (fun s => (a s).N) (r * (2 * (a t).N * (a t).M)) t) :
    HasDerivAt (fun s => (a s).M) (r * (a t).Mdot) t := by
  have h (i : Fin 4) := hasDerivAt_pi.mp hu i
  have d (i : Fin 4) := (h i).fun_mul (h i)
  have dp := (((d 0).fun_add (d 1)).fun_add (d 2)).fun_add (d 3)
  apply (((dp.div_const 4).const_sub 1).fun_add (hn.div_const 4)).congr_deriv
  simp only [Base.Mdot, dot, Pi.smul_apply, smul_eq_mul]
  ring

private theorem line_jet (w : ℂ)
    (hh : ∀ s, (a s).h = 1)
    (hu : HasDerivAt (fun s => (a s).U) (r • (a t).B) t)
    (hn : HasDerivAt (fun s => (a s).N) (r * (2 * (a t).N * (a t).M)) t)
    (hc : HasDerivAt (fun s => (a s).c) (r * ((a t).lam * (a t).c)) t)
    (he : 1 - (a t).e^2 ≠ 0) :
    HasDerivAt (fun s => (a s).line w) (r • (a t).lineDot) t := by
  have de : HasDerivAt (fun s => (a s).e) (r * ((a t).e * (a t).lam)) t := by
    simpa only [Base.e, hh, one_mul, mul_comm (a t).c] using hc
  have dl : HasDerivAt (fun s => (a s).lam) (r * ((a t).N * (a t).M)) t := by
    apply ((hn.div_const 2).sub_const 1).congr_deriv
    ring
  simp only [Base.line, Base.lineDot, Base.denom, hh, one_mul, one_smul]
  exact (accel_deriv hu hn de he).prodMk ((mass_deriv hu hn).prodMk (dl.const_add w))

private theorem state_regular {x : Data} (hx : x ∈ positiveData) (t : ℝ) :
    1 - (state x t).e^2 ≠ 0 := by
  simpa only [state, bg, Base.e, Base.toComplex, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_mul] using Complex.ofReal_ne_zero.mpr (interior hx t).e

/-- Along an interior orbit the gauge line has the Hubble-time derivative
given by the tilted gauge jet times the clock speed. -/
theorem state_line {x : Data} (hx : x ∈ positiveData) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun s => (state x s).line w)
      (speed x t • (state x t).lineDot) t :=
  line_jet (a := state x) w (state_h x) (state_U hx t) (state_N hx t) (state_c hx t)
    (state_regular hx t)

end Repeated

