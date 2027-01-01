module
public import Transition.TiltBase
public import Transition.WallBasic
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Readout
open Tilt

/-! A signed spatial derivative at fixed clock. The spatial derivative E on
the homogeneous solution is -e times its time derivative D. A Fourier
variation changes E by a multiple l of E. The four derivative variations
below are written before cancelling the time derivatives of the modes. -/

variable {K : Type*} [Field K]

def wedge (Dx Ex Dy Ey : K) := (Dx * Ey - Ex * Dy) / Dx

theorem homogeneous (x y e : K) : wedge x (-e*x) y (-e*y) = 0 := by
  unfold wedge
  rw [show x*(-e*y)- -e*x*y = 0 by ring, zero_div]

def linearWedge (x y e k l p q dp dq : K) :=
  (dp*(-e*y) + x*(k*q - e*dq - l*e*y) -
  (k*p - e*dp - l*e*x)*y - (-e*x)*dq) / x

theorem project {x : K} (hx : x ≠ 0) (y e k l p q dp dq : K) :
    linearWedge x y e k l p q dp dq = k*(q - y/x*p) := by
  unfold linearWedge
  field_simp
  ring

theorem project_invariant {x : K} (hx : x ≠ 0) (y e k l p q dp dq a : K) :
    linearWedge x y e k l (p+a*x) (q+a*y) dp dq =
      linearWedge x y e k 0 p q 0 0 := by
  rw [project hx, project hx]
  field_simp
  ring

variable [CharZero K]

def phiFirst (U v : Vec K) := v 0 + dot U v
def chiRate (a : Base K) := 4 + a.U 0 - 2*a.M
def phiRate (a : Base K) := phiFirst a.U a.B
def chiFirst (a : Base K) (ω : K) (v : Vec K) (g l : K) :=
  (v 2 - a.U 2*l + a.e*v 0)/(ω*a.c) - 2*g

def observed (a : Base K) (ω : K) (v : Vec K) (g l : K) :=
  ω*a.c*(phiFirst a.U v - phiRate a/chiRate a*chiFirst a ω v g l)

/-- The normalized velocity of the clock. -/
theorem chi_rate_eq (a : Base K) :
    chiRate a = 2+a.U 0+(dot a.U a.U-a.N)/2 := by
  unfold chiRate Base.M
  ring

/-- Homogeneity of chi follows from the areal VI relation
Z + e X = -4e together with the momentum row. -/
theorem clock_tilt (a : Base K) (hZ : a.U 2+a.e*a.U 0 = -4*a.e)
    (hc : a.constraint = 0) :
    a.U 2 + dot a.U (J a.U)/2 = -a.e*chiRate a := by
  unfold Base.constraint at hc
  unfold chiRate
  linear_combination hZ + 2*hc

omit [CharZero K] in
/-- A spatial relabelling shifts the scalar clock by the same
time shift as any other scalar depending only on the tilted time. -/
theorem chi_gauge (a : Base K) {ω : K} (hω : ω ≠ 0) (hc : a.c ≠ 0)
    (he : 1-a.e^2 ≠ 0) (hZ : a.U 2+a.e*a.U 0 = -4*a.e)
    (v : Vec K) (g l ξ : K) :
    chiFirst a ω (v-(a.h*ξ) • a.B) (g-a.h*ξ*a.M) (l-(ω+a.h*a.lam)*ξ) =
      chiFirst a ω v g l - a.h*ξ*chiRate a := by
  have hz : a.B 2+a.e*a.B 0 = a.lam*a.U 2 := by
    simpa [mix, J, F, Base.lam] using congrFun (a.mix_B he) 2
  simp only [chiFirst, chiRate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  unfold Base.e at *
  linear_combination ξ*(ω*hZ - a.h*hz)

omit [CharZero K] in
/-- Gauge cancellation including the variation of the lapse and tilt. -/
theorem gauge_invariant (a : Base K) {ω : K} (hω : ω ≠ 0) (hc : a.c ≠ 0)
    (he : 1-a.e^2 ≠ 0) (hZ : a.U 2+a.e*a.U 0 = -4*a.e)
    (hχ : chiRate a ≠ 0) (v : Vec K) (g l ξ : K) :
    observed a ω (v-(a.h*ξ) • a.B) (g-a.h*ξ*a.M) (l-(ω+a.h*a.lam)*ξ) =
      observed a ω v g l := by
  unfold observed
  rw [chi_gauge a hω hc he hZ]
  simp only [phiRate, phiFirst, dot_sub, dot_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- After imposing the linear momentum row, no bare inverse of the
frequency occurs. Only the ratio ω/(ω-hN/2) is needed. -/
def reduced (a : Base K) (ω : K) (f : Vec K) :=
  ω*a.c*phiFirst a.U f - phiRate a/chiRate a *
    (f 2+a.e*f 0 + ω/(ω-a.h*a.N/2)*dot a.U (J f+a.e • f))

theorem eliminate (a : Base K) {ω : K} (hω : ω ≠ 0) (hc : a.c ≠ 0)
    (hd : ω-a.h*a.N/2 ≠ 0) (f : Vec K) (g : K)
    (hg : a.c*(ω-a.h*a.N/2)*g + dot a.U (J f+a.e • f)/2 = 0) :
    observed a ω f g 0 = reduced a ω f := by
  have H : dot a.U (J f+a.e • f) = -2*(a.c*(ω-a.h*a.N/2)*g) := by
    linear_combination 2*hg
  unfold observed chiFirst reduced
  rw [H]
  generalize (ω-a.h*a.N/2) = d at hd ⊢
  generalize phiRate a / chiRate a = r
  field_simp
  ring

end Transition.Readout
