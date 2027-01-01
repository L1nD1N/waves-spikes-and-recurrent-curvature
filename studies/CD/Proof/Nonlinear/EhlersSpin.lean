module
public import Nonlinear.EhlersMobius
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace Nonlinear.Ehlers
open Transition.Tilt

/-! # Rotation of the four normalized variables

The order of the real vector is (X,Y,Z,W), as in the tilted model.
The two complex currents are W + iX and Y + iZ. The rotation angle
is allowed to vary. Its derivative supplies the nonlinear correction.
-/

def V (U : Vec ℝ) : ℂ := ⟨U 3, U 0⟩
def T (U : Vec ℝ) : ℂ := ⟨U 1, U 2⟩

def spin (h : ℂ) (U : Vec ℝ) : Vec ℝ :=
  ![(h*V U).im, (h*T U).re, (h*T U).im, (h*V U).re]

@[simp] theorem V_spin (h : ℂ) (U : Vec ℝ) : V (spin h U) = h*V U := rfl
@[simp] theorem T_spin (h : ℂ) (U : Vec ℝ) : T (spin h U) = h*T U := rfl

/-- The sum of squares in the scalar evolution is unchanged. -/
theorem spin_energy {h : ℂ} (hh : Complex.normSq h = 1) (U : Vec ℝ) :
    dot (spin h U) (spin h U) = dot U U := by
  calc
    _ = Complex.normSq h * dot U U := by
      simp [spin, V, T, dot, Complex.normSq_apply]
      ring
    _ = _ := by rw [hh, one_mul]

/-- The mixed product in the momentum constraint is unchanged. -/
theorem spin_flux {h : ℂ} (hh : Complex.normSq h = 1) (U : Vec ℝ) :
    dot (spin h U) (J (spin h U)) = dot U (J U) := by
  calc
    _ = Complex.normSq h * dot U (J U) := by
      simp [spin, V, T, dot, J, Complex.normSq_apply]
      ring
    _ = _ := by rw [hh, one_mul]

/-- The differentiated rotation in a direction with velocity v. -/
def spinRate (h v : ℂ) (U dU : Vec ℝ) : Vec ℝ :=
  spin (turn h v) U + spin h dU

/-- Algebraic covariance of the nonlinear wave system. This identity
uses the actual four components of the source F, including twist. -/
theorem spin_wave (h : ℂ) (N : ℝ) {U dU eU : Vec ℝ}
    (hw : dU = J eU + F U N) :
    spinRate h (V U) U dU = J (spinRate h (T U) U eU) + F (spin h U) N := by
  rw [hw]
  funext i
  fin_cases i <;> simp [spinRate, spin, V, T, turn, J, F] <;> ring

private theorem current_deriv {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun r => (⟨f r, g r⟩ : ℂ)) (⟨a,b⟩ : ℂ) t := by
  simp only [Complex.mk_eq_add_mul_I]
  exact hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)

/-- Actual derivatives of the rotated fields on a coordinate curve. -/
theorem spin_deriv (ε : ℝ) {U : ℝ → Vec ℝ} {z : ℝ → ℂ}
    {dU : Vec ℝ} {t : ℝ} {v : ℂ} (hz : 0 < (z t).im)
    (du : HasDerivAt U dU t) (dz : HasDerivAt z ((z t).im*v) t) :
    HasDerivAt (fun r => spin (phase ε (z r)) (U r))
      (spinRate (phase ε (z t)) v (U t) dU) t := by
  have H := hasDerivAt_pi.mp du
  have dh := phase_deriv ε hz dz
  have dv := dh.mul (current_deriv (H 3) (H 0))
  have dt := dh.mul (current_deriv (H 1) (H 2))
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dv
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dt
  · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t dt
  · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t dv

end Nonlinear.Ehlers
