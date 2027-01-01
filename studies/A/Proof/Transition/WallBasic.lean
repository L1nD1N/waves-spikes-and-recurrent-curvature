module
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! The four real coordinates in the two scalar equations are U, U′, V, V′.
For the wall they are p, p′, w, ρ. We factor the transformation via the
intermediate coordinates p, p′, N, β, where N = z w and β = ρ / z.
The frequency only enters in the final diagonal symplectic scaling. -/

abbrev Quad := Fin 4 → ℝ

def beta (T S : ℝ) (x : Quad) := -S*x 0 + T*x 2
def numerator (m T S : ℝ) (x : Quad) := S*x 1 + m*x 2 - T*x 3

def rotate (m T S : ℝ) (x : Quad) : Quad :=
  ![-T*x 0 - S*x 2, -T*x 1 - S*x 3 + m*S*beta T S x, numerator m T S x, beta T S x]

def unrotate (m T S : ℝ) (y : Quad) : Quad :=
  ![-T*y 0 - S*y 3, -T*y 1 + S*y 2 + m*S^2*y 0,
    -S*y 0 + T*y 3, -S*y 1 - T*y 2 + m*y 3 - m*S*T*y 0]

def dilate (z : ℝ) (y : Quad) : Quad := ![y 0, y 1, y 2/z, z*y 3]
def undilate (z : ℝ) (y : Quad) : Quad := ![y 0, y 1, z*y 2, y 3/z]

def toWall (m T S z : ℝ) (x : Quad) : Quad := dilate z (rotate m T S x)
def fromWall (m T S z : ℝ) (y : Quad) : Quad := unrotate m T S (undilate z y)

/-- The Wronskian in consecutive position-momentum pairs. -/
def omega (x y : Quad) : ℝ :=
  x 0*y 1 - x 1*y 0 + (x 2*y 3 - x 3*y 2)

variable {m T S z : ℝ}

theorem toWall_eq (m T S z : ℝ) (x : Quad) :
    toWall m T S z x =
      ![-T*x 0 - S*x 2, -T*x 1 - S*x 3 + m*S*beta T S x,
        numerator m T S x / z, z * beta T S x] := rfl

theorem fromWall_eq (m T S z : ℝ) (y : Quad) :
    fromWall m T S z y =
      ![-T*y 0 - S*(y 3/z), -T*y 1 + S*(z*y 2) + m*S^2*y 0,
        -S*y 0 + T*(y 3/z), -S*y 1 - T*(z*y 2) + m*(y 3/z) - m*S*T*y 0] := rfl

theorem unrotate_rotate (h : S^2 + T^2 = 1) (x : Quad) :
    unrotate m T S (rotate m T S x) = x := by
  funext i
  fin_cases i <;> simp [rotate,unrotate,beta,numerator]
  · linear_combination x 0 * h
  · linear_combination (x 1 - m*S*x 2) * h
  · linear_combination x 2 * h
  · linear_combination (x 3 + m*S*x 0) * h

theorem rotate_unrotate (h : S^2 + T^2 = 1) (y : Quad) :
    rotate m T S (unrotate m T S y) = y := by
  funext i
  fin_cases i <;> simp [rotate,unrotate,beta,numerator]
  · linear_combination y 0 * h
  · linear_combination (y 1 + m*S*y 3) * h
  · linear_combination (y 2 + m*S*y 0) * h
  · linear_combination y 3 * h

theorem undilate_dilate (hz : z ≠ 0) (x : Quad) : undilate z (dilate z x) = x := by
  funext i
  fin_cases i <;> simp [dilate,undilate,hz,mul_div_cancel₀]

theorem dilate_undilate (hz : z ≠ 0) (y : Quad) : dilate z (undilate z y) = y := by
  funext i
  fin_cases i <;> simp [dilate,undilate,hz,mul_div_cancel₀]

theorem fromWall_toWall (h : S^2 + T^2 = 1) (hz : z ≠ 0) (x : Quad) :
    fromWall m T S z (toWall m T S z x) = x := by
  rw [fromWall,toWall,undilate_dilate hz,unrotate_rotate h]

theorem toWall_fromWall (h : S^2 + T^2 = 1) (hz : z ≠ 0) (y : Quad) :
    toWall m T S z (fromWall m T S z y) = y := by
  rw [fromWall,toWall,rotate_unrotate h,dilate_undilate hz]

theorem omega_rotate (h : S^2 + T^2 = 1) (x y : Quad) :
    omega (rotate m T S x) (rotate m T S y) = omega x y := by
  simp [omega,rotate,numerator,beta]
  linear_combination (x 0*y 1 - x 1*y 0 + (x 2*y 3 - x 3*y 2) -
    m*S*(x 0*y 2 - x 2*y 0)) * h

theorem omega_dilate (hz : z ≠ 0) (x y : Quad) :
    omega (dilate z x) (dilate z y) = omega x y := by
  simp [omega,dilate]
  field_simp

theorem omega_toWall (h : S^2 + T^2 = 1) (hz : z ≠ 0) (x y : Quad) :
    omega (toWall m T S z x) (toWall m T S z y) = omega x y := by
  rw [toWall,toWall,omega_dilate hz,omega_rotate h]

theorem omega_fromWall (h : S^2 + T^2 = 1) (hz : z ≠ 0) (x y : Quad) :
    omega (fromWall m T S z x) (fromWall m T S z y) = omega x y := by
  rw [← omega_toWall (m := m) h hz (fromWall m T S z x),toWall_fromWall h hz,
    toWall_fromWall h hz]

/-- At any nonzero frequency the exact transformation is a linear
isomorphism. The inverse uses no division by a hyperbolic factor. -/
def wallEquiv (m : ℝ) (h : S^2 + T^2 = 1) (hz : z ≠ 0) : Quad ≃ₗ[ℝ] Quad where
  toFun := toWall m T S z
  invFun := fromWall m T S z
  left_inv := fromWall_toWall h hz
  right_inv := toWall_fromWall h hz
  map_add' x y := by
    funext i
    fin_cases i <;> simp [toWall_eq,numerator,beta] <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp [toWall_eq,numerator,beta] <;> ring

end Transition.Wall
