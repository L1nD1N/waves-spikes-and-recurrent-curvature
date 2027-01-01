module
public import Repeated.Jets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor

/-! # Integrability of the reconstructed orbit shapes

We use the original tilted Fourier phase. The two algebraic formulas recover
δP and exp(P) δQ at each time. Their derivatives in past Hubble time agree
with the time reconstruction equations by the triangular error identities.
-/

private theorem quotient_jet {n d : ℝ → ℂ} {n' d' y y' : ℂ} {t : ℝ}
    (hn : HasDerivAt n n' t) (hd : HasDerivAt d d' t) (hne : d t ≠ 0)
    (hy : d t * y = n t) (hy' : d' * y + d t * y' = n') :
    HasDerivAt (fun s => n s / d s) y' t := by
  apply (hn.fun_div hd hne).congr_deriv
  rw [← hy, ← hy', div_eq_iff (pow_ne_zero 2 hne)]
  ring

private theorem mode_component {m : ℝ → Mode ℂ} {v : Mode ℂ} {u : ℂ} {t : ℝ}
    (dm : HasDerivAt m (u • v) t) (i : Fin 4) :
    HasDerivAt (fun s => (m s).1 i) (u * v.1 i) t :=
  hasDerivAt_pi.mp (hasFDerivAt_fst.comp_hasDerivAt t dm) i

private theorem mode_lapse {m : ℝ → Mode ℂ} {v : Mode ℂ} {u : ℂ} {t : ℝ}
    (dm : HasDerivAt m (u • v) t) :
    HasDerivAt (fun s => (m s).2.2) (u * v.2.2) t :=
  by simpa using dm.hasFDerivAt.snd.snd.hasDerivAt

variable {x : Data}

private theorem tilt_deriv (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => (state x s).e)
      (speed x t * ((state x t).lam * (state x t).e)) t := by
  simp only [Base.e, state_h, one_mul]
  exact state_c hx t

private theorem zero_errors (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    (t : ℝ) (v : Mode ℂ) :
    let a := state x t
    let p := a.pRead (freq k) v
    let q := a.qRead (freq k) v p
    a.pError (freq k) v p = 0 ∧ a.qError (freq k) v p q = 0 := by
  exact (Base.recover_fourier _ k (interior hx t).c hk v _ _).mpr ⟨rfl, rfl⟩

/-- The spatial primitive differentiates to the X variation. -/
theorem primitive_deriv (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    {m : ℝ → Mode ℂ} (t : ℝ)
    (dm : HasDerivAt m (speed x t • ((state x t).rhs (freq k) (m t))) t) :
    HasDerivAt (fun s => (state x s).pRead (freq k) (m s))
      (speed x t * Base.pRate (m t)) t := by
  have hc : (state x t).c ≠ 0 := Complex.ofReal_ne_zero.mpr (interior hx t).c
  have he : 1 - (state x t).e^2 ≠ 0 := Base.toComplex_tilt _ (interior hx t).e
  have hp := (zero_errors hx hk t (m t)).1
  have H := (state x t).pError_rate (freq k) he (m t) ((state x t).pRead (freq k) (m t))
  rw [hp, mul_zero] at H
  have dU := hasDerivAt_pi.mp (state_U hx t)
  have dn := ((mode_component dm 2).sub ((dU 2).mul (mode_lapse dm))).add
    ((tilt_deriv hx t).mul (mode_component dm 0))
  apply quotient_jet dn ((state_c hx t).const_mul (freq k))
    (mul_ne_zero (freq_ne hk) hc) (sub_eq_zero.mp hp)
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold Base.pErrorDot at H
  linear_combination speed x t * H

/-- The second spatial primitive differentiates to the transported shear rate. -/
theorem shape_deriv (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    {m : ℝ → Mode ℂ} (t : ℝ)
    (dm : HasDerivAt m (speed x t • ((state x t).rhs (freq k) (m t))) t) :
    HasDerivAt (fun s => (state x s).qRead (freq k) (m s)
      ((state x s).pRead (freq k) (m s)))
      (speed x t * (state x t).qRate (m t) ((state x t).pRead (freq k) (m t))
        ((state x t).qRead (freq k) (m t) ((state x t).pRead (freq k) (m t)))) t := by
  have hc : (state x t).c ≠ 0 := Complex.ofReal_ne_zero.mpr (interior hx t).c
  have he : 1 - (state x t).e^2 ≠ 0 := Base.toComplex_tilt _ (interior hx t).e
  have hw : freq k + 3 * (state x t).h ≠ 0 := by
    intro hz
    exact hk (by simpa [freq, state_h] using congrArg Complex.im hz)
  obtain ⟨hp, hq⟩ := zero_errors hx hk t (m t)
  let p := (state x t).pRead (freq k) (m t)
  have H := (state x t).qError_rate (freq k) he (state_Z hx t) (m t) p
    ((state x t).qRead (freq k) (m t) p)
  rw [hq, hp, mul_zero, mul_zero, sub_zero] at H
  have dU := hasDerivAt_pi.mp (state_U hx t)
  have de := tilt_deriv hx t
  have dn := (((mode_component dm 3).sub ((dU 3).mul (mode_lapse dm))).add
    (de.mul (mode_component dm 1))).sub
      (((dU 3).add (de.mul (dU 1))).mul (primitive_deriv hx hk t dm))
  have dh : HasDerivAt (fun s => (state x s).h) 0 t := by
    simp only [state_h]
    exact hasDerivAt_const _ _
  apply quotient_jet dn (((dh.const_mul 3).const_add (freq k)).mul (state_c hx t))
    (mul_ne_zero hw hc) (sub_eq_zero.mp hq)
  simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
  unfold Base.qErrorDot at H
  linear_combination speed x t * H

end Repeated
