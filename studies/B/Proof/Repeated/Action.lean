module
public import Repeated.Base
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Instances.Matrix

/-! Action of the tilted generator and its fundamental matrix on a fixed wave. -/

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt
open scoped Matrix.Norms.Elementwise

private theorem lower_add (a : Base ℂ) (w : ℂ) (x y : Wave) :
    a.lower w (x + y) = a.lower w x + a.lower w y := by
  have hf : Fu a.U a.N (x + y) = Fu a.U a.N x + Fu a.U a.N y := by
    have H := Fu_sub a.U a.N (x + y) y
    rw [add_sub_cancel_right] at H
    exact sub_eq_iff_eq_add.mp H.symm
  have hr : a.read w (x + y) = a.read w x + a.read w y := by
    simp only [Base.read, mix_add, J_add, dot_add, neg_add, add_div]
  simp only [Base.lower, hf, unmix_add, hr, mul_add, add_smul]
  abel

private def action (a : Base ℂ) (w : ℂ) : Wave →ₗ[ℂ] Wave where
  toFun f := a.reduced w f + (w*a.e^2/(1-a.e^2)) • f
  map_add' x y := by
    simp only [Base.reduced, J_add, smul_add, unmix_add, lower_add]
    abel
  map_smul' r x := by
    simp only [RingHom.id_apply, Base.reduced, J_smul, Base.lower_smul, smul_add]
    rw [smul_comm (w*a.c) r, unmix_smul, smul_comm (w*a.e^2/(1-a.e^2)) r]

/-- The columns of the generator recover the reduced equation with the scalar drift. -/
theorem generator_apply (a : Base ℂ) (w : ℂ) (f : Wave) :
    (generator a w).mulVec f = a.reduced w f + (w*a.e^2/(1-a.e^2)) • f :=
  LinearMap.toMatrix'_mulVec (action a w) f

/-- Apply the matrix evolution to the same initial vector at every time. -/
theorem solution_apply {A F : ℝ → Mat} (h : ∀ t, HasDerivAt F (A t * F t) t)
    (v : Wave) (t : ℝ) :
    HasDerivAt (fun s => (F s).mulVec v) ((A t).mulVec ((F t).mulVec v)) t := by
  let T : Mat →L[ℝ] Wave :=
    { toFun := fun M => M.mulVec v
      map_add' := fun M N => Matrix.add_mulVec M N v
      map_smul' := fun r M => Matrix.smul_mulVec r M v
      cont := continuous_id.matrix_mulVec continuous_const }
  rw [Matrix.mulVec_mulVec]
  exact T.hasFDerivAt.comp_hasDerivAt t (h t)

end Repeated
