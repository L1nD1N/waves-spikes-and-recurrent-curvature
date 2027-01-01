module
public import Bianchi32.LogVolDerivative

@[expose] public section
noncomputable section
namespace Bianchi32.LogVol
open BianchiZero BianchiPast BianchiAttractor Set
open scoped Real

/-! Expand along the hyperbolic sine row. Only three directional
derivatives of the other components are needed. -/

def e (j : Fin 4) : Vec := Pi.single j 1

theorem det_along_second (F : Vec →L[ℝ] Vec)
    (h₀ : F (e 0) 1 = 0) (h₁ : F (e 1) 1 = 0) (h₃ : F (e 3) 1 = 0) :
    F.det = -F (e 2) 1 * (
      F (e 0) 0 * F (e 1) 2 * F (e 3) 3 - F (e 0) 0 * F (e 3) 2 * F (e 1) 3 -
      F (e 1) 0 * F (e 0) 2 * F (e 3) 3 + F (e 1) 0 * F (e 3) 2 * F (e 0) 3 +
      F (e 3) 0 * F (e 0) 2 * F (e 1) 3 - F (e 3) 0 * F (e 1) 2 * F (e 0) 3) := by
  let M := LinearMap.toMatrix' F.toLinearMap
  have he (i j : Fin 4) : M i j = F (e j) i := LinearMap.toMatrix'_apply _ _ _
  change F.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix']
  change M.det = _
  rw [Matrix.det_succ_row M 1,Fin.sum_univ_four]
  simp only [he,h₀,h₁,h₃,mul_zero,zero_mul,zero_add,add_zero,Matrix.det_fin_three,
    Matrix.submatrix_apply]
  norm_num
  exact Or.inl rfl

theorem dL_apply (x v : Vec) (hv : v 2 = 0) :
    dL x v = L x * (v 1-v 0) := by
  simp [dL,dA,component,hv,L,A]
  ring

theorem dR_apply (x v : Vec) (hv : v 2 = 0) :
    dR x v = (A x^2 * v 1 - L x^2 * (v 1-v 0)) / R x := by
  have he : dA x v = A x * v 1 := by
    simp [dA,component,hv,A]
    ring
  simp [dR,component,hv,he,dL_apply x v hv,nsmul_eq_mul]
  ring

theorem dW_apply (x v : Vec) (hv : v 2 = 0) :
    dW x v = (R x * Real.cos (x 3) * v 3 + Real.sin (x 3) * dR x v) /
      Real.cosh (x 2) := by
  simp [dW,component,hv]
  ring

theorem dU_apply (x v : Vec) (hv : v 2 = 0) :
    dU x v = √3 * (-R x * Real.sin (x 3) * v 3 + Real.cos (x 3) * dR x v) +
      Real.sinh (x 2) * dW x v := by
  simp [dU,component,hv]
  ring


theorem dChart_rows (x v : Vec) :
    dChart x v 0 = dU x v ∧
    dChart x v 1 = Real.cosh (x 2) * v 2 ∧
    dChart x v 2 = dW x v ∧
    dChart x v 3 = dL x v := ⟨rfl,rfl,rfl,rfl⟩

private theorem cofactor (x : Vec) :
    (dChart x).det = Real.cosh (x 2) * L x *
      ((dU x (e 0) + dU x (e 1)) * dW x (e 3) -
      dU x (e 3) * (dW x (e 0) + dW x (e 1))) := by
  have hv : ∀ j : Fin 4, dChart x (e j) 1 = Real.cosh (x 2) * (e j 2) :=
    fun j => (dChart_rows _ _).2.1
  rw [det_along_second _ (by rw [hv]; simp [e])
    (by rw [hv]; simp [e]) (by rw [hv]; simp [e])]
  have h₀ : dL x (e 0) = -L x := by rw [dL_apply x (e 0) (by simp [e])]; simp [e]
  have h₁ : dL x (e 1) = L x := by rw [dL_apply x (e 1) (by simp [e])]; simp [e]
  have h₃ : dL x (e 3) = 0 := by rw [dL_apply x (e 3) (by simp [e])]; simp [e]
  have h₂ : dChart x (e 2) 1 = Real.cosh (x 2) := by rw [hv]; simp [e]
  simp only [h₂, fun v => (dChart_rows x v).1,fun v => (dChart_rows x v).2.2.1,
    fun v => (dChart_rows x v).2.2.2,h₀,h₁,h₃]
  ring

private theorem polar (x : Vec) :
    (dU x (e 0) + dU x (e 1)) * dW x (e 3) -
      dU x (e 3) * (dW x (e 0) + dW x (e 1)) =
    √3 * R x * (dR x (e 0) + dR x (e 1)) / Real.cosh (x 2) := by
  have h₀ : e 0 2 = 0 := by simp [e]
  have h₁ : e 1 2 = 0 := by simp [e]
  have h₃ : e 3 2 = 0 := by simp [e]
  rw [dU_apply _ _ h₀,dU_apply _ _ h₁,dU_apply _ _ h₃,
    dW_apply _ _ h₀,dW_apply _ _ h₁,dW_apply _ _ h₃]
  simp only [show e 0 3 = 0 by simp [e],show e 1 3 = 0 by simp [e],
    show e 3 3 = 1 by simp [e]]
  linear_combination (√3 * R x * (dR x (e 0)+dR x (e 1)) / Real.cosh (x 2)) *
    Real.sin_sq_add_cos_sq (x 3)

theorem det_chart {x : Vec} (hx : x ∈ domain) :
    (dChart x).det = √3 * L x * A x ^ 2 := by
  have hr : dR x (e 0) + dR x (e 1) = A x ^ 2 / R x := by
    rw [dR_apply x (e 0) (by simp [e]),dR_apply x (e 1) (by simp [e])]
    simp [e]
    ring
  rw [cofactor,polar,hr]
  have h := R_pos hx
  have := Real.cosh_pos (x 2)
  field_simp

end Bianchi32.LogVol
