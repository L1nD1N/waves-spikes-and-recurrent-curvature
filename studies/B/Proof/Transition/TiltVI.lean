module
public import Transition.TiltBase
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # The real VI background in the tilted chart

The six Hubble-normalized coordinates are x,z,r,b,n,a. We store d = 2−z
so that Δ = d²−a² is the dimensionless squared area gradient. A prime
refers to past Hubble time τ. A dot refers to t with dt/dτ = Δ/d. -/

structure VI where
  x : ℝ
  d : ℝ
  r : ℝ
  b : ℝ
  n : ℝ
  a : ℝ

namespace VI
variable (q : VI)

def z := 2-q.d
def S := q.n^2+q.a^2
def G := q.x^2 + q.x*q.z + q.z^2 + 3*(q.r^2+q.b^2+q.n^2+q.a^2) - 3
def momentum := q.x*q.a + 2*q.b*q.n
def delta := q.d^2-q.a^2

def rho : ℝ := Real.sqrt 3
theorem rho_sq : rho^2 = 3 := Real.sq_sqrt (by norm_num)
theorem rho_pair (x y : ℝ) : rho*x*(rho*y) = 3*x*y := by
  linear_combination x*y*rho_sq

/-- Both signs of the spatial area derivative, including the exact
constraint residuals. -/
theorem area_plus :
    q.d+q.a = (q.d+q.a)^2/4 + (q.x+q.z/2+3*q.a/2)^2/3 +
      q.r^2 + (q.b+q.n)^2 - q.G/3 - q.momentum := by
  unfold G momentum z
  ring

theorem area_minus :
    q.d-q.a = (q.d-q.a)^2/4 + (q.x+q.z/2-3*q.a/2)^2/3 +
      q.r^2 + (q.b-q.n)^2 - q.G/3 + q.momentum := by
  unfold G momentum z
  ring

theorem timelike (hG : q.G = 0) (hJ : q.momentum = 0) (hr : q.r ≠ 0) :
    0 < q.d ∧ 0 < q.delta := by
  have hp : 0 < q.d+q.a := by rw [q.area_plus,hG,hJ]; simp only [zero_div,sub_zero]; positivity
  have hm : 0 < q.d-q.a := by rw [q.area_minus,hG,hJ]; simp only [zero_div,sub_zero,add_zero]; positivity
  exact ⟨by linarith, by rw [delta, sq_sub_sq]; exact mul_pos hp hm⟩

/-- The original past Hubble vector field, with 2−z in the second slot. -/
def prime : VI :=
  ⟨2*q.S*q.x-6*q.b^2+8*q.n^2, 2*q.S*q.d-q.a^2-6*q.r^2,
    (2*q.S-q.x-2*q.z)*q.r, (2*q.S+2*q.x+q.z)*q.b-4*q.n*q.a,
    -2*(1-q.S+q.x)*q.n+3*q.b*q.a, (2*q.S-q.d)*q.a⟩

theorem z_rate : -q.prime.d = 2*q.S*q.z + 6*q.r^2 - 4*q.n^2 - 3*q.a^2 := by
  unfold prime S z
  ring

def deltaPrime := 2*(q.d*q.prime.d - q.a*q.prime.a)
def num : Vec ℝ :=
  ![-q.d*(1+q.x)+2*q.a^2, rho*(q.d*q.b-q.a*q.n),
    q.a*(1+q.x-2*q.d), rho*(q.d*q.n-q.a*q.b)]

def numPrime : Vec ℝ :=
  ![-q.prime.d*(1+q.x)-q.d*q.prime.x+4*q.a*q.prime.a,
    rho*(q.prime.d*q.b+q.d*q.prime.b-q.prime.a*q.n-q.a*q.prime.n),
    q.prime.a*(1+q.x-2*q.d)+q.a*(q.prime.x-2*q.prime.d),
    rho*(q.prime.d*q.n+q.d*q.prime.n-q.prime.a*q.b-q.a*q.prime.b)]

/-- Differentiated shear variables and their formal t derivatives. -/
def U : Vec ℝ := fun i => 2*q.num i/q.delta
def Udot : Vec ℝ :=
  fun i => 2*q.d*(q.delta*q.numPrime i - q.deltaPrime*q.num i)/q.delta^3

def N := 12*q.r^2/q.delta
def Ndot := 12*q.d*(q.delta*(2*q.r*q.prime.r)-q.deltaPrime*q.r^2)/q.delta^3

/-- c is the areal light speed, e = hc is the signed tilt. -/
def base (c : ℝ) : Base ℝ := ⟨q.U, c, q.a/(q.d*c), q.N⟩

theorem base_e {c : ℝ} (hc : c ≠ 0) : (q.base c).e = q.a/q.d := by
  change q.a/(q.d*c)*c = _
  rw [←div_div, div_mul_cancel₀ _ hc]

theorem tilt_sq {c : ℝ} (hc : c ≠ 0) (hd : q.d ≠ 0) :
    1-(q.base c).e^2 = q.delta/q.d^2 := by
  rw [q.base_e hc,delta]
  field_simp

theorem shear_tilt {c : ℝ} (hc : c ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    q.U 2 + (q.base c).e*(q.U 0+4) = 0 := by
  rw [q.base_e hc]
  simp [U,num]
  field_simp
  unfold delta
  ring

/-- The derivatives of log c and μ = log |K| + β + s obtained directly
from the Hubble and frame factors in the areal metric. -/
def logSpeedDot := q.d/q.delta*((1+q.z)-(3-2*q.S)-q.prime.d/q.d)
def muDot := 2+q.U 0/2 - q.d/q.delta*(3-2*q.S+q.deltaPrime/(2*q.delta))

theorem speed_eq (c : ℝ) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    q.logSpeedDot = (q.base c).lam := by
  simp only [logSpeedDot, Base.lam, base, prime, N, z]
  field_simp
  unfold delta
  ring

theorem strength_rate (hΔ : q.delta ≠ 0) : q.Ndot = 2*q.N*q.muDot := by
  simp [Ndot, N, muDot, U, num, prime, z]
  field_simp
  unfold delta
  ring

end VI
end Transition.Tilt
