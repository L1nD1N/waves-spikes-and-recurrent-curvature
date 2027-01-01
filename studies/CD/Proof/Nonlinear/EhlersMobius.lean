module
public import Transition.TiltBase
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
noncomputable section
namespace Nonlinear.Ehlers
open scoped ComplexConjugate

/-! # The fractional linear map on the complex twist potential

The same one-dimensional calculation applies to each of the two areal
directions. The input derivative is the imaginary part of the potential
times the normalized complex velocity v.
-/

def den (ε : ℝ) (z : ℂ) := 1 + ε*z
def mobius (ε : ℝ) (z : ℂ) := z / den ε z
def phase (ε : ℝ) (z : ℂ) := conj (den ε z) / den ε z

/-- Derivative of the phase when v is the velocity before rotation. -/
def turn (h v : ℂ) := -Complex.I * h * (((h*v).re - v.re : ℝ) : ℂ)

theorem den_ne (ε : ℝ) {z : ℂ} (hz : 0 < z.im) : den ε z ≠ 0 := by
  intro he
  have hi : ε*z.im = 0 := by simpa [den] using congrArg Complex.im he
  have he' := (mul_eq_zero.mp hi).resolve_right hz.ne'
  simp [den, he'] at he

theorem mobius_im (ε : ℝ) (z : ℂ) :
    (mobius ε z).im = z.im / Complex.normSq (den ε z) := by
  rw [mobius, Complex.div_im, ← sub_div]
  congr 1
  simp [den]
  ring

theorem mobius_pos (ε : ℝ) {z : ℂ} (hz : 0 < z.im) : 0 < (mobius ε z).im := by
  rw [mobius_im]
  exact div_pos hz (Complex.normSq_pos.mpr (den_ne ε hz))

theorem phase_unit (ε : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Complex.normSq (phase ε z) = 1 := by
  rw [phase, Complex.normSq_div, Complex.normSq_conj,
    div_self (Complex.normSq_pos.mpr (den_ne ε hz)).ne']

private theorem turn_identity (h v : ℂ) (hh : Complex.normSq h = 1) :
    2*Complex.I*turn h v = (1-h)*(conj v - h*v) := by
  have hu : h * conj h = 1 := by rw [Complex.mul_conj, hh, Complex.ofReal_one]
  rw [turn, Complex.ofReal_sub, Complex.re_eq_add_conj, Complex.re_eq_add_conj, map_mul]
  rw [show 2*Complex.I*(-Complex.I*h*((h*v+conj h*conj v)/2-(v+conj v)/2)) =
      -Complex.I^2*h*(h*v+conj h*conj v-(v+conj v)) by ring, Complex.I_sq]
  linear_combination conj v * hu

private theorem turn_quotient (ε : ℝ) {z : ℂ} (hz : 0 < z.im) (v : ℂ) :
    (conj ((ε : ℂ)*(z.im*v)) * den ε z -
      conj (den ε z) * ((ε : ℂ)*(z.im*v))) / den ε z ^ 2 = turn (phase ε z) v := by
  have h := den_ne ε hz
  have ha : den ε z - conj (den ε z) = 2*Complex.I*ε*z.im := by
    rw [Complex.sub_conj]
    simp [den]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) Complex.I_ne_zero)
  rw [turn_identity _ _ (phase_unit ε hz)]
  simp only [map_mul, Complex.conj_ofReal, phase]
  field_simp
  linear_combination -(den ε z * conj v - conj (den ε z)*v) * ha

variable {z : ℝ → ℂ} {t : ℝ} {v : ℂ}

/-- The new normalized complex velocity is the old one times the unit phase. -/
theorem mobius_deriv (ε : ℝ) (hz : 0 < (z t).im)
    (dz : HasDerivAt z ((z t).im*v) t) :
    HasDerivAt (fun r => mobius ε (z r))
      ((mobius ε (z t)).im * (phase ε (z t) * v)) t := by
  have dA : HasDerivAt (fun r => den ε (z r)) ((ε : ℂ)*((z t).im*v)) t :=
    (dz.const_mul (ε : ℂ)).const_add 1
  have h := den_ne ε hz
  have hc : conj (den ε (z t)) ≠ 0 := by simpa using h
  apply (dz.fun_div dA h).congr_deriv
  rw [mobius_im, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, phase]
  field_simp
  unfold den
  ring

theorem phase_deriv (ε : ℝ) (hz : 0 < (z t).im)
    (dz : HasDerivAt z ((z t).im*v) t) :
    HasDerivAt (fun r => phase ε (z r)) (turn (phase ε (z t)) v) t := by
  have dA : HasDerivAt (fun r => den ε (z r)) ((ε : ℂ)*((z t).im*v)) t :=
    (dz.const_mul (ε : ℂ)).const_add 1
  have dB := dA.star
  rw [Complex.star_def] at dB
  exact (dB.fun_div dA (den_ne ε hz)).congr_deriv (turn_quotient ε hz v)

end Nonlinear.Ehlers
