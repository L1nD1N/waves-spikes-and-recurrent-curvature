module
public import Transition.WallProfile
public import Transition.ShearBase

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! Equation (2) as an invertible linear map on four coefficients.
The two oscillator pairs are supplied at the time of evaluation. Their
Wronskians fix the pullback of the wall symplectic form. -/

def asQuad (x : Shear.Seed) : Quad := ![x.U.val, x.U.rate, x.V.val, x.V.rate]
def asSeed (x : Quad) : Shear.Seed := ⟨⟨x 0,x 1⟩,⟨x 2,x 3⟩⟩

theorem asQuad_asSeed (x : Quad) : asQuad (asSeed x) = x := by
  funext i
  fin_cases i <;> rfl

theorem asSeed_asQuad (x : Shear.Seed) : asSeed (asQuad x) = x := rfl

def H (m T S z : ℝ) (b : Shear.Frame) (c : Quad) : Quad :=
  toWall m T S z (asQuad (Shear.expand b c))

def Hinv (m T S z : ℝ) (b : Shear.Frame) (y : Quad) : Quad :=
  Shear.read b (asSeed (fromWall m T S z y))

variable {T S z : ℝ} {b : Shear.Frame}

/-- Connection to the scaled state used for shear matching. -/
theorem H_scaled (m T S z : ℝ) (b : Shear.Frame) (c : Quad) :
    let a := Shear.wall m T S 1 (Shear.expand b c)
    H m T S z b c = ![a.P.val, a.P.rate, a.N / z, z * a.B] := by
  simp [H, Shear.wall, toWall_eq, asQuad, beta, numerator]

theorem Hinv_H (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) (c : Quad) :
    Hinv m T S z b (H m T S z b c) = c := by
  rw [Hinv,H,fromWall_toWall h hz,asSeed_asQuad,Shear.read_expand hb]

theorem H_Hinv (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) (y : Quad) :
    H m T S z b (Hinv m T S z b y) = y := by
  rw [Hinv,H,Shear.expand_read hb,asQuad_asSeed,toWall_fromWall h hz]

theorem omega_H (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) (c d : Quad) :
    omega (H m T S z b c) (H m T S z b d) = Shear.wr * omega c d := by
  rw [H,H,omega_toWall h hz]
  exact Shear.expand_form hb c d

def expandLinear (b : Shear.Frame) : Quad →ₗ[ℝ] Quad where
  toFun c := asQuad (Shear.expand b c)
  map_add' x y := by
    funext i
    fin_cases i <;> simp [asQuad,Shear.expand,Shear.Pair.eval] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [asQuad,Shear.expand,Shear.Pair.eval] <;> ring

def fundamental (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) (hb : b.valid) :
    Quad ≃ₗ[ℝ] Quad where
  toFun := H m T S z b
  invFun := Hinv m T S z b
  left_inv := Hinv_H m h hz hb
  right_inv := H_Hinv m h hz hb
  map_add' := ((wallEquiv m h hz).toLinearMap.comp (expandLinear b)).map_add
  map_smul' := ((wallEquiv m h hz).toLinearMap.comp (expandLinear b)).map_smul

end Transition.Wall
