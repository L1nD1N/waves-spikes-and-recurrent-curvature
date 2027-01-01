module
public import Repeated.Weight
public import Repeated.Optics
public import Repeated.Cocycle
public import Repeated.Continuous
public import Repeated.Action
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32
open scoped Matrix.Norms.Elementwise

/-! # Exact transport on observational cuts

The free variables evolve even where a measurement chart is singular.
Only the two displayed cuts need a valid chart. -/

def pivot (z : State) := (bg z).U 3 + (bg z).e * (bg z).U 1
def Good (z : State) : Prop := rate (bg z) ≠ 0 ∧ pivot z ≠ 0

def boundary (z : State) : ℂ :=
  let q := vi z
  pivot z * (q.d : ℂ)^2 / (rate (bg z) * (q.delta : ℂ)^2)

def screen (x : Data) (k t : ℝ) : Mat := observation (bg (orbit x t)) (freq k)
def travel (x : Data) (k s t : ℝ) : Mat := fund (evolution x k) s t
def measured (x : Data) (k s t : ℝ) : Mat := screen x k t * travel x k s t
def transfer (x : Data) (k s t : ℝ) : Mat := measured x k s t * (screen x k s)⁻¹

variable {x : Data} {k s t : ℝ}

theorem travel_deriv (hx : x ∈ positiveData) (hk : k ≠ 0) (s t : ℝ) :
    HasDerivAt (travel x k s) (evolution x k t * travel x k s t) t :=
  fund_deriv _ (evolution_continuous hx hk) s t

theorem travel_self (hx : x ∈ positiveData) (hk : k ≠ 0) (s : ℝ) :
    travel x k s s = 1 := fund_self _ (evolution_continuous hx hk) s

theorem travel_volume (hx : x ∈ positiveData) (hk : k ≠ 0) (s t : ℝ) :
    (travel x k s t).det = weightAt x k t / weightAt x k s :=
  derivative_volume hx hk (travel_self hx hk s) (travel_deriv hx hk s) t

theorem boundary_ne (hx : x ∈ positiveData) (ht : Good (orbit x t)) :
    boundary (orbit x t) ≠ 0 := by
  have h := interior hx t
  exact div_ne_zero (mul_ne_zero ht.2 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.d.ne')))
    (mul_ne_zero ht.1 (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr h.delta.ne')))

theorem screen_weight (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : rate (bg (orbit x t)) ≠ 0) :
    (screen x k t).det * weightAt x k t =
      (Real.exp (2*Sclock x t) : ℂ) * boundary (orbit x t) / (2 * freq k) := by
  have h := interior hx t
  have hh : (bg (orbit x t)).h = 1 := by simp [bg, Base.toComplex, tilt]
  have hc : (bg (orbit x t)).c ≠ 0 := Complex.ofReal_ne_zero.mpr h.c
  rw [screen, obs_det _ _ hh hc (freq_ne hk) (E_ne _ hk) ht]
  unfold weightAt realWeight boundary pivot twistRatio
  unfold bg at ht ⊢
  generalize vi (orbit x t) = q at *
  have hd := D_ne q hk
  have he := E_ne q hk
  have ha := Complex.ofReal_ne_zero.mpr h.a.ne'
  have hu := Complex.ofReal_ne_zero.mpr h.d.ne'
  have hv := Complex.ofReal_ne_zero.mpr h.delta.ne'
  have hw := freq_ne hk
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    show (tilt q).toComplex.c = (q.a:ℂ)/q.d by simp [tilt, Base.toComplex],
    show (tilt q).toComplex.N = (q.N:ℂ) from rfl]
  generalize (tilt q).toComplex.U 3 + (tilt q).toComplex.e * (tilt q).toComplex.U 1 = H
  generalize freq k - (q.N:ℂ)/2 = E at he ⊢
  generalize freq k + (tilt q).toComplex.lam = D at hd ⊢
  field_simp

theorem measured_volume (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : rate (bg (orbit x t)) ≠ 0) (s : ℝ) :
    (measured x k s t).det = (Real.exp (2*Sclock x t) : ℂ) *
      (boundary (orbit x t) / (2 * freq k * weightAt x k s)) := by
  rw [measured, Matrix.det_mul, travel_volume hx hk, ← mul_div_assoc, screen_weight hx hk ht]
  ring

theorem screen_ne (hx : x ∈ positiveData) (hk : k ≠ 0) (ht : Good (orbit x t)) :
    (screen x k t).det ≠ 0 := by
  apply left_ne_zero_of_mul (b := weightAt x k t)
  rw [screen_weight hx hk ht.1]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (boundary_ne hx ht)) (mul_ne_zero two_ne_zero (freq_ne hk))

/-- The measured determinant has no frequency dependence, even in phase. -/
theorem transfer_volume (hx : x ∈ positiveData) (hk : k ≠ 0)
    (hs : Good (orbit x s)) (ht : Good (orbit x t)) :
    (transfer x k s t).det = (Real.exp (2*(Sclock x t-Sclock x s)) : ℂ) *
      (boundary (orbit x t) / boundary (orbit x s)) := by
  have he : (screen x k s).det = (measured x k s s).det := by
    rw [measured, travel_self hx hk, mul_one]
  rw [transfer, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, he,
    measured_volume hx hk ht.1, measured_volume hx hk hs.1, mul_sub, Real.exp_sub,
    Complex.ofReal_div]
  have hw := weight_ne hx hk s
  have hk' := freq_ne hk
  have hb := boundary_ne hx hs
  have hc := Complex.ofReal_ne_zero.mpr (Real.exp_pos (2*Sclock x s)).ne'
  field_simp

theorem transfer_mul (hx : x ∈ positiveData) (hk : k ≠ 0) {u : ℝ}
    (hu : Good (orbit x u)) (s t : ℝ) :
    transfer x k u t * transfer x k s u = transfer x k s t := by
  have hn := isUnit_iff_ne_zero.mpr (screen_ne hx hk hu)
  have he : travel x k u t * travel x k s u = travel x k s t :=
    fund_mul _ (evolution_continuous hx hk) s u t
  unfold transfer measured
  simp only [mul_assoc]
  rw [← mul_assoc (screen x k u)⁻¹, Matrix.nonsing_inv_mul _ hn, one_mul,
    ← mul_assoc (travel x k u t), he]

end Repeated
