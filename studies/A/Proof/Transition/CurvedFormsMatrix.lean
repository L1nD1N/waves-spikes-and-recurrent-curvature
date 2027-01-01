module
public import Transition.CurvedForms
public import Transition.CurvedGaussBase
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section
namespace Transition.Curved
open Matrix
open scoped Matrix

/-! Quadratic and cubic traces of the full electric and magnetic matrices.
No condition of diagonality or commutation is needed for these identities. -/

theorem inner_trace (A B : Sym) : inner A B = trace (matrix A * matrix B) := by
  simp [inner, Weyl.dot, matrix, trace, Fin.sum_univ_three]
  ring

theorem matrix_square (A : Sym) : matrix (square A) = (matrix A)^2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [square, matrix, sq, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem forms_trace (p : Pair) :
    let E := matrix p.1
    let B := matrix p.2
    forms p = (8 * (trace (E^2) - trace (B^2)), 16 * trace (E * B),
      3 * trace (E^2 * B) - trace (B^3)) := by
  simp only [forms, inner_trace, matrix_square, pow_succ _ 2, sq]

/-- The full complex symmetric matrix E + i B in the spatial frame. -/
def complexMatrix (p : Pair) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.ofRealHom.mapMatrix (matrix p.1) +
    Complex.I • Complex.ofRealHom.mapMatrix (matrix p.2)

private theorem trace_real (A : Matrix (Fin 3) (Fin 3) ℝ) :
    trace (Complex.ofRealHom.mapMatrix A) = ((trace A : ℝ) : ℂ) :=
  (AddMonoidHom.map_trace Complex.ofRealHom A).symm

private theorem product_real (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    Complex.ofRealHom.mapMatrix A * Complex.ofRealHom.mapMatrix B =
      Complex.ofRealHom.mapMatrix (A * B) :=
  (map_mul _ _ _).symm

private theorem complex_trace (E B : Matrix (Fin 3) (Fin 3) ℝ) :
    let Z := Complex.ofRealHom.mapMatrix E + Complex.I • Complex.ofRealHom.mapMatrix B
    ((trace (Z^2)).re, (trace (Z^2)).im, (trace (Z^3)).im) =
      (trace (E^2) - trace (B^2), 2 * trace (E * B), 3 * trace (E^2 * B) - trace (B^3)) := by
  simp only [pow_succ _ 2, sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    product_real, trace_add, trace_smul, trace_real, smul_eq_mul]
  simp [trace_mul_comm B E, trace_mul_cycle E B E, trace_mul_cycle B E E]
  split_ands <;> ring

/-- K and P are the two parts of 8 tr((E+iB)²). The third coordinate
is Im tr((E+iB)³). -/
theorem forms_complex (p : Pair) :
    forms p = (8 * (trace (complexMatrix p ^ 2)).re, 8 * (trace (complexMatrix p ^ 2)).im,
      (trace (complexMatrix p ^ 3)).im) := by
  have he := complex_trace (matrix p.1) (matrix p.2)
  simp only [Prod.mk.injEq] at he
  unfold complexMatrix
  rw [forms_trace]
  obtain ⟨h₀,h₁,h₂⟩ := he
  rw [h₀,h₁,h₂]
  simp only [Prod.mk.injEq, true_and, and_true]
  ring

end Transition.Curved
