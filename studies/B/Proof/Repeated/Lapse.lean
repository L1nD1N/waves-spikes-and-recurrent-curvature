module
public import Repeated.Jets

/-! The lapse reconstructed from the constraint in the original spatial coordinate. -/

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor

private def lapseRate (a : Base ℂ) (w : ℂ) (v : Wave) : ℂ :=
  (a.rhs w (a.lift w v)).2.1 - (a.N * a.read w v / a.denom w) * (a.line w).2.1

/-- Subtract exactly the multiple of the gauge line that keeps the last component zero. -/
private theorem section_rate (a : Base ℂ) (w : ℂ) (v : Wave) (hd : a.denom w ≠ 0) :
    (a.reduced w v, lapseRate a w v, (0 : ℂ)) =
      a.rhs w (a.lift w v) - (a.N * a.read w v / a.denom w) • a.line w := by
  refine Prod.ext (a.reduced_eq w v).symm (Prod.ext rfl ?_)
  simp [Base.rhs, Base.line, Base.lift, hd]

private theorem section_constraint (a : Base ℂ) (w : ℂ) (v : Wave)
    (he : 1 - a.e ^ 2 ≠ 0) (hc : a.constraint = 0)
    (hd : a.denom w ≠ 0) (hD : a.coeff w ≠ 0) :
    a.linDot w (a.lift w v) (a.reduced w v, lapseRate a w v, 0) = 0 := by
  have split (m n : Mode ℂ) :
      a.linDot w (a.lift w v) (m - n) =
        a.linDot w (a.lift w v) m - a.lin w n := by
    simp only [Base.linDot, Base.lin, Prod.fst_sub, Prod.snd_sub, mix_sub, J_sub, dot_sub]
    ring
  rw [section_rate a w v hd, split, a.propagate w he hc, a.lin_lift w hD,
    a.lin_smul, a.lin_line w he, hc, mul_zero, mul_zero, mul_zero, sub_zero]

private theorem quotient_jet {y d : ℝ → ℂ} {dy dd r : ℂ} {t : ℝ}
    (hy : HasDerivAt y dy t) (hd : HasDerivAt d dd t) (hne : d t ≠ 0)
    (hr : dy = dd * (y t / d t) + d t * r) :
    HasDerivAt (fun s => y s / d s) r t := by
  apply (hy.div hd hne).congr_deriv
  rw [hr]
  field_simp
  ring

private theorem dot_jet {u v : ℝ → Wave} {du dv : Wave} {t : ℝ}
    (hu : ∀ i, HasDerivAt (fun s => u s i) (du i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv i) t) :
    HasDerivAt (fun s => dot (u s) (v s)) (dot du (v t) + dot (u t) dv) t := by
  apply ((((hu 0).fun_mul (hv 0)).fun_add ((hu 1).fun_mul (hv 1))).fun_add
    ((hu 2).fun_mul (hv 2)) |>.fun_add ((hu 3).fun_mul (hv 3))).congr_deriv
  unfold dot
  ring

private theorem lapse_jet {a : ℝ → Base ℂ} {f : ℝ → Wave} {t : ℝ} {w c : ℂ}
    (he : 1 - (a t).e ^ 2 ≠ 0) (hc : (a t).constraint = 0)
    (hd : (a t).denom w ≠ 0) (hD : (a t).coeff w ≠ 0)
    (du : ∀ i, HasDerivAt (fun s => (a s).U i) ((c • (a t).B) i) t)
    (de : HasDerivAt (fun s => (a s).e) (c * ((a t).lam * (a t).e)) t)
    (dc : HasDerivAt (fun s => (a s).c) (c * ((a t).lam * (a t).c)) t)
    (dn : HasDerivAt (fun s => (a s).N) (c * (2 * (a t).N * (a t).M)) t)
    (df : HasDerivAt f (c • (a t).reduced w (f t)) t) :
    HasDerivAt (fun s => (a s).read w (f s)) (c * lapseRate (a t) w (f t)) t := by
  have dD : HasDerivAt (fun s => (a s).coeff w)
      (c * ((a t).lam * (a t).coeff w - (a t).e * (a t).N * (a t).M)) t := by
    apply ((dc.mul_const w).fun_sub ((de.fun_mul dn).div_const 2)).congr_deriv
    unfold Base.coeff
    ring
  have df' := hasDerivAt_pi.mp df
  have dj : ∀ i, HasDerivAt (fun s => J (f s) i)
      (J (c • (a t).reduced w (f t)) i) t := by
    intro i
    fin_cases i
    · exact df' 2
    · exact df' 3
    · exact df' 0
    · exact df' 1
  have d₁ := dot_jet (u := fun s => (a s).U) (v := fun s => J (f s)) du dj
  have d₂ := dot_jet (u := fun s => (a s).U) (v := f) du df'
  have dy : HasDerivAt (fun s => -dot (a s).U (J (mix (a s).e (f s))))
      (-(c * (dot (a t).B (J (mix (a t).e (f t))) +
        dot (a t).U (J (mix (a t).e ((a t).reduced w (f t)))) +
        (a t).e * (a t).lam * dot (a t).U (f t)))) t := by
    simp only [Transition.Tilt.mix, J_add, J_smul, J_J, dot_add, dot_smul]
    apply (d₁.fun_add (de.fun_mul d₂)).neg.congr_deriv
    rw [dot_comm (c • (a t).B) (J (f t)), dot_comm (c • (a t).B) (f t),
      dot_smul, dot_smul, dot_comm (f t) (a t).B, dot_comm (J (f t)) (a t).B]
    simp only [J_smul, dot_smul]
    ring
  apply quotient_jet dy (dD.const_mul 2) (mul_ne_zero two_ne_zero hD)
  have H := section_constraint (a t) w (f t) he hc hd hD
  simp only [Base.linDot, Base.lift, mul_zero, sub_zero, Base.read] at H
  linear_combination -2 * c * H

/-- The derivative in the spatial gauge with zero log-speed variation,
before any time-dependent phase translation. -/
theorem lapse_deriv {x : Data} (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    {f : ℝ → Wave} (t : ℝ)
    (df : HasDerivAt f (speed x t • ((state x t).reduced (freq k) (f t))) t) :
    HasDerivAt (fun s => (state x s).read (freq k) (f s))
      (speed x t * ((state x t).rhs (freq k) ((state x t).lift (freq k) (f t))).2.1 -
       speed x t * ((state x t).N * (state x t).read (freq k) (f t) /
         (state x t).denom (freq k)) * ((state x t).line (freq k)).2.1) t := by
  have h := interior hx t
  let a := tilt (vi (orbit x t))
  have de : HasDerivAt (fun s => (state x s).e)
      (speed x t * ((state x t).lam * (state x t).e)) t := by
    simp only [Base.e, state_h, one_mul]
    exact state_c hx t
  have H := lapse_jet (a := state x) (w := freq k) (a.toComplex_tilt h.e)
    h.constraint (a.denom_ne k hk) (a.coeff_ne k hk h.c)
    (hasDerivAt_pi.mp (state_U hx t)) de (state_c hx t) (state_N hx t) df
  simpa only [lapseRate, mul_sub, ← mul_assoc] using H

end Repeated
