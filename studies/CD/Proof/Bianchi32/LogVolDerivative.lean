module
public import Bianchi32.LogVolCoords

@[expose] public section
noncomputable section
namespace Bianchi32.LogVol
open BianchiZero BianchiPast BianchiAttractor Set
open scoped Real

/-! Fréchet differential of the inverse chart on the open positive
radius locus. This calculation never differentiates the argument itself,
so there is no exception at the branch cut. -/

def component (i : Fin 4) : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj i

def dA (x : Vec) : Vec →L[ℝ] ℝ :=
  Real.exp (x 1) • (Real.sinh (x 2) • component 2) +
    Real.cosh (x 2) • (Real.exp (x 1) • component 1)

def dL (x : Vec) : Vec →L[ℝ] ℝ :=
  A x • (Real.exp (-x 0) • (-component 0)) + Real.exp (-x 0) • dA x

def dR (x : Vec) : Vec →L[ℝ] ℝ :=
  (1 / (2 * R x)) • (((2:ℕ) • A x ^ (2-1)) • dA x -
    ((2:ℕ) • Real.cosh (x 2) ^ (2-1)) • (Real.sinh (x 2) • component 2) -
    ((2:ℕ) • L x ^ (2-1)) • dL x)

def dW (x : Vec) : Vec →L[ℝ] ℝ :=
  (R x * Real.sin (x 3)) • ((-1 / Real.cosh (x 2) ^ 2) •
    (Real.sinh (x 2) • component 2)) +
  (Real.cosh (x 2))⁻¹ • (R x • (Real.cos (x 3) • component 3) +
    Real.sin (x 3) • dR x)

def dU (x : Vec) : Vec →L[ℝ] ℝ :=
  √3 • (R x • (-Real.sin (x 3) • component 3) + Real.cos (x 3) • dR x) +
  (Real.sinh (x 2) • dW x + W x • (Real.cosh (x 2) • component 2))

def dChart (x : Vec) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![dU x, Real.cosh (x 2) • component 2, dW x, dL x]

variable {x : Vec}

theorem deriv_component (x : Vec) (i : Fin 4) :
    HasFDerivAt (fun z : Vec => z i) (component i) x := hasFDerivAt_apply i x

theorem deriv_A (x : Vec) : HasFDerivAt A (dA x) x :=
  (deriv_component x 1).exp.mul (deriv_component x 2).cosh

theorem deriv_L (x : Vec) : HasFDerivAt L (dL x) x :=
  (deriv_A x).mul (deriv_component x 0).neg.exp

theorem deriv_R (hx : x ∈ domain) : HasFDerivAt R (dR x) x :=
  ((((deriv_A x).pow 2).sub ((deriv_component x 2).cosh.pow 2)).sub
    ((deriv_L x).pow 2)).sqrt (radSq_pos hx).ne'

theorem deriv_W (hx : x ∈ domain) : HasFDerivAt W (dW x) x := by
  have hc := (deriv_component x 2).cosh
  have hi := ((hasDerivAt_id' (Real.cosh (x 2))).inv (Real.cosh_pos _).ne').comp_hasFDerivAt x hc
  have hd := ((deriv_R hx).mul (deriv_component x 3).sin).mul hi
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)

theorem deriv_chart (hx : x ∈ domain) : HasFDerivAt chart (dChart x) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact (((deriv_R hx).mul (deriv_component x 3).cos).const_mul (√3)).add
      ((deriv_component x 2).sinh.mul (deriv_W hx))
  · exact (deriv_component x 2).sinh
  · exact deriv_W hx
  · exact deriv_L x

end Bianchi32.LogVol
