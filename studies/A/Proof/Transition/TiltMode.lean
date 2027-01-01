module
public import Transition.TiltBase

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # First jets of Fourier modes on tilted homogeneous slices

Use ω = iκ. The mode consists of v = δU, g = δμ and l = δ log c.
In particular l is half the variation of log α. All twist variations
are zero. The formulas are polynomial apart from the inversion of I+εJ.
-/

abbrev Mode (K : Type*) := Vec K × K × K

namespace Base
variable {K : Type*} [Field K] (a : Base K) (ω : K)

def denom := ω + a.h*a.lam
def coeff := a.c*ω - a.e*a.N/2

/-- Linearized constraint before eliminating the time derivative of g. -/
def raw (m : Mode K) (dg : K) :=
  a.c*ω*m.2.1 - a.e*dg - a.e*a.M*m.2.2 + dot a.U (J m.1)/2

def lin (m : Mode K) :=
  a.coeff ω * m.2.1 + dot a.U (J (mix a.e m.1))/2 - a.e*a.M*m.2.2

def forcing (m : Mode K) :=
  (ω*a.c) • J m.1 + Fu a.U a.N m.1 +
    (a.N*m.2.1) • a.U - (a.e*m.2.2) • J a.B

def rhs (m : Mode K) : Mode K :=
  (unmix a.e (a.forcing ω m), -dot a.U m.1/2+a.N*m.2.1/2, a.N*m.2.1)

/-- The infinitesimal spatial relabeling with amplitude −1. -/
def line : Mode K := (a.h • a.B, a.h*a.M, a.denom ω)

def lineDot : Mode K := (a.h • a.Bdot, a.h*a.Mdot, a.h*a.N*a.M)

theorem mixed_rhs (he : 1-a.e^2 ≠ 0) (m : Mode K) :
    mix a.e (a.rhs ω m).1 = a.forcing ω m := mix_unmix _ _ he

theorem rhs_sub (m n : Mode K) :
    a.rhs ω (m - n) = a.rhs ω m - a.rhs ω n := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [rhs, forcing, Prod.fst_sub, Prod.snd_sub, J_sub, Fu_sub, unmix_sub]
    funext i
    simp only [unmix_add, unmix_sub, unmix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  · simp only [rhs, Prod.fst_sub, Prod.snd_sub, dot_sub]
    ring
  · simp only [rhs, Prod.fst_sub, Prod.snd_sub]
    ring

theorem rhs_smul (r : K) (m : Mode K) : a.rhs ω (r • m) = r • a.rhs ω m := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [rhs, forcing, Prod.smul_fst, Prod.smul_snd, J_smul, Fu_smul,
      unmix_add, unmix_sub, unmix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [rhs, Prod.smul_fst, Prod.smul_snd, dot_smul, smul_eq_mul]
    ring
  · simp only [rhs, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

theorem lin_sub (m n : Mode K) :
    a.lin ω (m - n) = a.lin ω m - a.lin ω n := by
  simp only [lin, Prod.fst_sub, Prod.snd_sub, mix_sub, J_sub, dot_sub]
  ring

theorem lin_smul (r : K) (m : Mode K) : a.lin ω (r • m) = r * a.lin ω m := by
  simp only [lin, Prod.smul_fst, Prod.smul_snd, mix_smul, J_smul, dot_smul, smul_eq_mul]
  ring

/-- The spatial gauge line is itself an exact solution of the full modal ODE. -/
theorem rhs_line : a.rhs ω (a.line ω) = a.lineDot := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change unmix _ _ = a.h • unmix a.e _
    rw [← unmix_smul]
    congr 1
    funext i
    simp only [forcing, line, denom, Fu_smul, J_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, e]
    ring
  · simp only [rhs, line, lineDot, Mdot, dot_smul]
    ring
  · simp only [rhs, line, lineDot]
    ring

/-- Formal derivative of C₁ along a first jet. -/
def linDot (m dm : Mode K) :=
  (a.lam*a.coeff ω - a.e*a.N*a.M)*m.2.1 + a.coeff ω*dm.2.1
  + (dot a.B (J (mix a.e m.1)) + dot a.U (J (mix a.e dm.1))
     + a.e*a.lam*dot a.U m.1)/2
  - (a.e*a.lam*a.M + a.e*a.Mdot)*m.2.2 - a.e*a.M*dm.2.2

variable [CharZero K]

theorem raw_rhs (m : Mode K) : a.raw ω m (a.rhs ω m).2.1 = a.lin ω m := by
  simp only [raw, rhs, lin, coeff, mix, J_add, J_smul, J_J, dot_add, dot_smul]
  ring

theorem lin_line (he : 1-a.e^2 ≠ 0) :
    a.lin ω (a.line ω) = a.h*(a.N-1)*a.constraint := by
  simp only [lin, line, mix_smul, a.mix_B he, J_smul, dot_smul, flux,
    coeff, denom, constraint, lam]
  unfold e
  ring

/-- Off the constraint surface the extra term is exactly δN times C. -/
theorem lin_rate (he : 1-a.e^2 ≠ 0) (m : Mode K) :
    a.linDot ω m (a.rhs ω m) =
      (a.N-1)*a.lin ω m + 2*a.N*m.2.1*a.constraint := by
  unfold linDot
  rw [dot_J_mix a.B, a.mix_B he, a.mixed_rhs ω he]
  simp only [forcing, J_sub, J_add, J_smul, J_J, dot_sub, dot_add, dot_smul,
    lin, mix, rhs, Mdot, coeff, lam, constraint]
  linear_combination (flux_linear a.U a.N m.1)/2

theorem propagate (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0) (m : Mode K) :
    a.linDot ω m (a.rhs ω m) = (a.N-1)*a.lin ω m := by
  rw [a.lin_rate ω he, hc, mul_zero, add_zero]

end Base

end Transition.Tilt
