module
public import Transition.WallSolutions
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section
namespace Transition.Wall

open scoped Matrix

/-! Literal 4 × 4 matrices, with each column obtained by activating one
coefficient. The matrix ODE uses left multiplication by the generator. -/

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ

def Hmat (m T S z : ℝ) (b : Shear.Frame) : Mat :=
  Matrix.of fun i j => H m T S z b (Pi.single j 1) i

def HinvMat (m T S z : ℝ) (b : Shear.Frame) : Mat :=
  Matrix.of fun i j => Hinv m T S z b (Pi.single j 1) i

def generator (m T S z : ℝ) : Mat :=
  !![0, 1, 0, 0;
     -(z^2+2*m^2*S^2), 0, -(2*m*S*z), 0;
     0, 0, 1-m*T, 1;
     -(2*m*S*z), 0, -z^2, -(1-m*T)]

theorem generator_mulVec (m T S z : ℝ) (x : Quad) :
    generator m T S z *ᵥ x = wallRHS m T S z x := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,generator,wallRHS] <;> ring

section
variable {T S z : ℝ} {b : Shear.Frame}

theorem Hmat_mulVec (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) (c : Quad) :
    Hmat m T S z b *ᵥ c = H m T S z b c :=
  LinearMap.toMatrix'_mulVec (fundamental m h hz hb).toLinearMap c

theorem HinvMat_mulVec (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) (y : Quad) :
    HinvMat m T S z b *ᵥ y = Hinv m T S z b y :=
  LinearMap.toMatrix'_mulVec (fundamental m h hz hb).symm.toLinearMap y

theorem Hmat_mul_HinvMat (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) :
    Hmat m T S z b * HinvMat m T S z b = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro y
  rw [← Matrix.mulVec_mulVec,HinvMat_mulVec m h hz hb,Hmat_mulVec m h hz hb,
    H_Hinv m h hz hb,Matrix.one_mulVec]

theorem HinvMat_mul_Hmat (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) :
    HinvMat m T S z b * Hmat m T S z b = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro c
  rw [← Matrix.mulVec_mulVec,Hmat_mulVec m h hz hb,HinvMat_mulVec m h hz hb,
    Hinv_H m h hz hb,Matrix.one_mulVec]

end

variable {m t : ℝ} {S T z : ℝ → ℝ} {b : ℝ → Shear.Frame}

theorem Hmat_deriv_entry (h : ProfileAt m T S z t) (hb : FrameAt m z b t) (i j : Fin 4) :
    HasDerivAt (fun s => Hmat m (T s) (S s) (z s) (b s) i j)
      ((generator m (T t) (S t) (z t) * Hmat m (T t) (S t) (z t) (b t)) i j) t := by
  have hd := hasDerivAt_pi.mp (H_deriv h hb (Pi.single j 1)) i
  rw [← generator_mulVec] at hd
  exact hd

theorem Hmat_deriv (h : ProfileAt m T S z t) (hb : FrameAt m z b t) :
    HasDerivAt (fun s => Hmat m (T s) (S s) (z s) (b s))
      (generator m (T t) (S t) (z t) * Hmat m (T t) (S t) (z t) (b t)) t := by
  change HasDerivAt (fun s i j => Hmat m (T s) (S s) (z s) (b s) i j)
    (fun i j => (generator m (T t) (S t) (z t) * Hmat m (T t) (S t) (z t) (b t)) i j) t
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (Hmat_deriv_entry h hb i)

end Transition.Wall
