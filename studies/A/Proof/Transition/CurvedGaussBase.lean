module
public import Transition.CurvedBase
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section
noncomputable section
namespace Transition.Curved
open scoped Matrix

/-- Symmetric matrices are encoded by their diagonal and the cyclic
off-diagonal entries 23, 31 and 12 in the oriented spatial frame. -/
def matrix (A : Sym) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A.1.1, A.2.2.2, A.2.2.1;
     A.2.2.2, A.1.2.1, A.2.1;
     A.2.2.1, A.2.1, A.1.2.2]

theorem matrix_symmetric (A : Sym) : (matrix A)ᵀ = matrix A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Transition.Curved

