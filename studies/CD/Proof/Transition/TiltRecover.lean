module
public import Transition.TiltPhase

@[expose] public section
noncomputable section
namespace Transition.Tilt.Base

/-! # Reconstruction of the two undifferentiated variations

Let p = δP, q = exp(P) δQ in this file. The factors 3h in the tilted
spatial equations come from ∂θ P at fixed t, which is exactly −3h.
The two reconstruction errors form a triangular homogeneous system.
-/

variable {K : Type*} [Field K] (a : Base K) (ω : K)

def pData (m : Mode K) :=
  m.1 2 - a.U 2*m.2.2 + a.e*m.1 0

def qData (m : Mode K) (p : K) :=
  m.1 3 - a.U 3*m.2.2 + a.e*m.1 1 - (a.U 3+a.e*a.U 1)*p

def pRead (m : Mode K) := a.pData m/(ω*a.c)
def qRead (m : Mode K) (p : K) := a.qData m p/((ω+3*a.h)*a.c)

def pError (m : Mode K) (p : K) := ω*a.c*p - a.pData m
def qError (m : Mode K) (p q : K) := (ω+3*a.h)*a.c*q - a.qData m p

theorem recover_iff (hc : a.c ≠ 0) (hw : ω ≠ 0) (hw' : ω+3*a.h ≠ 0)
    (m : Mode K) (p q : K) :
    a.pError ω m p = 0 ∧ a.qError ω m p q = 0 ↔
      p = a.pRead ω m ∧ q = a.qRead ω m p := by
  rw [pError, qError, sub_eq_zero, sub_eq_zero, pRead, qRead,
    eq_div_iff (mul_ne_zero hw hc), eq_div_iff (mul_ne_zero hw' hc),
    mul_comm p, mul_comm q]

def pRate (m : Mode K) := m.1 0
def qRate (m : Mode K) (p q : K) := (1+a.U 0)*q + m.1 1 - a.U 1*p

def pErrorDot (m dm : Mode K) (p dp : K) :=
  ω*a.c*(a.lam*p + dp) - dm.1 2 + a.B 2*m.2.2 + a.U 2*dm.2.2
    - a.e*(a.lam*m.1 0+dm.1 0)

def qErrorDot (m dm : Mode K) (p q dp dq : K) :=
  (ω+3*a.h)*a.c*(a.lam*q+dq) - dm.1 3 + a.B 3*m.2.2 + a.U 3*dm.2.2
    - a.e*(a.lam*m.1 1+dm.1 1)
    + (a.B 3 + a.e*(a.lam*a.U 1+a.B 1))*p + (a.U 3+a.e*a.U 1)*dp

theorem pError_rate (he : 1-a.e^2 ≠ 0) (m : Mode K) (p : K) :
    a.pErrorDot ω m (a.rhs ω m) p (pRate m) = a.lam*a.pError ω m p := by
  have H := congrFun (a.mixed_rhs ω he m) 2
  have HB := congrFun (a.mix_B he) 2
  change _ - _ + _ + a.U 2 * (a.N*m.2.1) - _ = _
  simp [forcing, Fu, mix, J, F] at H HB
  unfold pError pData pRate lam
  linear_combination -H + m.2.2*HB

theorem qError_rate (he : 1-a.e^2 ≠ 0) (hz : a.U 2 + a.e*(a.U 0+4) = 0)
    (m : Mode K) (p q : K) :
    a.qErrorDot ω m (a.rhs ω m) p q (pRate m) (a.qRate m p q) =
      (a.N/2+a.U 0)*a.qError ω m p q - a.U 1*a.pError ω m p := by
  have H := congrFun (a.mixed_rhs ω he m) 3
  have HB := congrFun (a.mix_B he) 3
  simp [forcing, Fu, mix, J, F] at H HB
  unfold qErrorDot
  rw [show (a.rhs ω m).2.2 = a.N*m.2.1 by rfl]
  unfold qError pError qData pData qRate pRate lam e
  unfold e at H HB hz
  linear_combination -H + (m.2.2+p)*HB + (m.1 1-a.U 1*p)*hz

theorem recover_fourier (a : Base ℝ) (κ : ℝ) (hc : a.c ≠ 0) (hk : κ ≠ 0)
    (m : Mode ℂ) (p q : ℂ) :
    a.toComplex.pError (freq κ) m p = 0 ∧ a.toComplex.qError (freq κ) m p q = 0 ↔
      p = a.toComplex.pRead (freq κ) m ∧ q = a.toComplex.qRead (freq κ) m p := by
  apply a.toComplex.recover_iff
  · exact Complex.ofReal_ne_zero.mpr hc
  · intro H
    exact hk (by simpa [freq] using congrArg Complex.im H)
  · intro H
    exact hk (by simpa [freq, toComplex] using congrArg Complex.im H)

end Transition.Tilt.Base
