module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # The tilted homogeneous equations

The coordinate order is X,Y,Z,W. Real coefficients give the background.
Over the complex numbers the dot product is bilinear, since one argument
is a real background and the other is a Fourier amplitude. -/

abbrev Vec (K : Type*) := Fin 4 → K

variable {K : Type*} [Field K]

def J (v : Vec K) : Vec K := ![v 2, v 3, v 0, v 1]
def dot (u v : Vec K) : K := u 0*v 0 + u 1*v 1 + u 2*v 2 + u 3*v 3

def mix (e : K) (v : Vec K) : Vec K := v + e • J v
def unmix (e : K) (v : Vec K) : Vec K := (1-e^2)⁻¹ • mix (-e) v

section Maps
variable (u v : Vec K) (r e : K)

omit [Field K] in
@[simp] theorem J_J : J (J v) = v := by
  funext i
  fin_cases i <;> rfl

theorem J_add : J (u + v) = J u + J v := by funext i; fin_cases i <;> rfl
theorem J_sub : J (u - v) = J u - J v := by funext i; fin_cases i <;> rfl
theorem J_smul : J (r • v) = r • J v := by funext i; fin_cases i <;> rfl

theorem dot_comm : dot u v = dot v u := by unfold dot; ring
theorem dot_J : dot (J u) v = dot u (J v) := by simp [dot,J]; ring
theorem dot_add (w : Vec K) : dot u (v + w) = dot u v + dot u w := by simp [dot]; ring
theorem dot_sub (w : Vec K) : dot u (v - w) = dot u v - dot u w := by simp [dot]; ring
theorem dot_smul : dot u (r • v) = r * dot u v := by simp [dot]; ring

theorem mix_add : mix e (u + v) = mix e u + mix e v := by
  simp only [mix, J_add, smul_add]
  abel

theorem mix_sub : mix e (u - v) = mix e u - mix e v := by
  simp only [mix, J_sub, smul_sub]
  abel

theorem mix_smul : mix e (r • v) = r • mix e v := by
  simp only [mix, J_smul, smul_add, smul_comm e r]

theorem unmix_add : unmix e (u + v) = unmix e u + unmix e v := by
  simp only [unmix, mix_add, smul_add]

theorem unmix_sub : unmix e (u - v) = unmix e u - unmix e v := by
  simp only [unmix, mix_sub, smul_sub]

theorem unmix_smul : unmix e (r • v) = r • unmix e v := by
  simp only [unmix, mix_smul, smul_comm ((1-e^2)⁻¹) r]

theorem unmix_mix (he : 1-e^2 ≠ 0) : unmix e (mix e v) = v := by
  funext i
  simp only [unmix, mix, J_add, J_smul, J_J, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  field_simp
  ring

theorem mix_unmix (he : 1-e^2 ≠ 0) : mix e (unmix e v) = v := by
  funext i
  simp only [unmix, mix, J_add, J_smul, J_J, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  field_simp
  ring

theorem dot_J_mix : dot u (J (mix e v)) = dot v (J (mix e u)) := by
  simp only [mix, J_add, J_smul, J_J, dot_add, dot_smul]
  rw [dot_comm v u, dot_comm v (J u), dot_J]

end Maps

/-- The non-principal terms at fixed twist strength N. -/
def F (U : Vec K) (N : K) : Vec K :=
  ![N/2*U 0 + U 1^2 - U 3^2,
    (N/2-1-U 0)*U 1 + U 2*U 3,
    (N/2-1)*U 2, (N/2+U 0)*U 3 - U 2*U 1]

/-- Differential in U alone. The extra term from δN = 2Ng is NgU. -/
def Fu (U : Vec K) (N : K) (v : Vec K) : Vec K :=
  ![N/2*v 0 + 2*U 1*v 1 - 2*U 3*v 3,
    (N/2-1-U 0)*v 1 - U 1*v 0 + U 2*v 3 + U 3*v 2,
    (N/2-1)*v 2, (N/2+U 0)*v 3 + U 3*v 0 - U 2*v 1 - U 1*v 2]

theorem Fu_sub (U : Vec K) (N : K) (u v : Vec K) :
    Fu U N (u-v) = Fu U N u - Fu U N v := by
  funext i
  fin_cases i <;> simp [Fu] <;> ring

theorem Fu_smul (U : Vec K) (N r : K) (v : Vec K) :
    Fu U N (r • v) = r • Fu U N v := by
  funext i
  fin_cases i <;> simp [Fu] <;> ring

variable [CharZero K]

theorem flux (U : Vec K) (N : K) :
    dot U (J (F U N)) = (N-1) * dot U (J U)/2 := by
  simp [dot,J,F]
  ring

theorem flux_linear (U : Vec K) (N : K) (v : Vec K) :
    dot v (J (F U N)) + dot U (J (Fu U N v)) = (N-1) * dot U (J v) := by
  simp [dot,J,F,Fu]
  ring

structure Base (K : Type*) where
  U : Vec K
  c : K
  h : K
  N : K

namespace Base
variable (a : Base K)

def e := a.h*a.c
def lam := a.N/2-1
def M := 1-dot a.U a.U/4+a.N/4
def B := unmix a.e (F a.U a.N)
def constraint := dot a.U (J a.U)/4-a.e*a.M

/-- Background rates c′ = λc, N′ = 2NM, U′ = B. The tilt h is constant. -/
def Mdot := -dot a.U a.B/2+a.N*a.M/2
def Bdot := unmix a.e
  (Fu a.U a.N a.B + (a.N*a.M) • a.U - (a.e*a.lam) • J a.B)
def constraintDot :=
  dot a.U (J a.B)/2 - a.e*a.lam*a.M - a.e*a.Mdot

omit [CharZero K] in
theorem mix_B (he : 1-a.e^2 ≠ 0) : mix a.e a.B = F a.U a.N :=
  mix_unmix _ _ he

/-- The homogeneous residual obeys C′ = (N−1) C, even off constraint. -/
theorem constraint_rate (he : 1-a.e^2 ≠ 0) :
    a.constraintDot = (a.N-1)*a.constraint := by
  have H := flux a.U a.N
  rw [← a.mix_B he, mix, J_add, J_smul, J_J, dot_add, dot_smul] at H
  unfold constraintDot Mdot constraint lam
  linear_combination H/2

end Base

end Transition.Tilt
