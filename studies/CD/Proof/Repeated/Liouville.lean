module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Instances.Matrix

/-! Liouville's determinant formula for the complex mode propagator. -/

@[expose] public section

noncomputable section

namespace Repeated

open scoped Matrix.Norms.Elementwise

/-- Differentiate in the rows. No invertibility of the evolving matrix is needed. -/
private theorem det_deriv_aux {ι : Type} [Fintype ι] [DecidableEq ι]
    {F : ℝ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {t : ℝ}
    (h : HasDerivAt F (A * F t) t) :
    HasDerivAt (fun s => (F s).det) (A.trace * (F t).det) t := by
  let D : ContinuousMultilinearMap ℂ (fun _ : ι => ι → ℂ) ℂ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap,
      (continuous_id (X := Matrix ι ι ℂ)).matrix_det⟩
  have hrow (i : ι) : (A * F t) i = ∑ j, A i j • F t j := by
    funext j
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hd : D.linearDeriv (F t) (A * F t) = A.trace * (F t).det := by
    erw [ContinuousMultilinearMap.linearDeriv_apply, Matrix.trace, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ((F t).updateRow i ((A * F t) i)).det = A i i * (F t).det
    rw [hrow i]
    exact Matrix.det_updateRow_sum (F t) i (A i)
  rw [← hd]
  exact ((D.hasFDerivAt (F t)).restrictScalars ℝ).comp_hasDerivAt t h

/-- Liouville identity for the complex mode propagator. -/
theorem det_deriv {F : ℝ → Matrix (Fin 4) (Fin 4) ℂ} {A : Matrix (Fin 4) (Fin 4) ℂ} {t : ℝ}
    (h : HasDerivAt F (A * F t) t) :
    HasDerivAt (fun s => (F s).det) (A.trace * (F t).det) t := by
  exact det_deriv_aux h

end Repeated
