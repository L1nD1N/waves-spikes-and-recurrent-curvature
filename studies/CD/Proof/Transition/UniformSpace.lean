module
public import Transition.Tilt
public import Transition.Propagate
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Transition.Uniform
open Tilt

/-! # The augmented dynamics as a Hilbert space operator

We use the usual Euclidean norm on the four differentiated modes followed
by the two primitives. The common principal operator is J on the first
four entries and zero on the last two. -/

abbrev Space := EuclideanSpace ℂ (Fin 6)
abbrev Op := Space →L[ℂ] Space

def pack : Aug ℂ ≃ₗ[ℂ] Space where
  toFun x := WithLp.toLp 2 ![x.1 0,x.1 1,x.1 2,x.1 3,x.2.1,x.2.2]
  invFun v := (![v 0,v 1,v 2,v 3],v 4,v 5)
  left_inv x := by
    refine Prod.ext ?_ (Prod.ext rfl rfl)
    funext i
    fin_cases i <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl
  map_add' x y := by
    ext i
    fin_cases i <;> rfl
  map_smul' t x := by
    ext i
    fin_cases i <;> rfl

def principalRaw : Aug ℂ →ₗ[ℂ] Aug ℂ where
  toFun x := (J x.1,0,0)
  map_add' x y := by simp [J_add]
  map_smul' t x := by simp [J_smul]

def conjugate (A : Aug ℂ →ₗ[ℂ] Aug ℂ) : Op :=
  LinearMap.toContinuousLinearMap (pack.toLinearMap.comp (A.comp pack.symm.toLinearMap))

theorem conjugate_pack (A : Aug ℂ →ₗ[ℂ] Aug ℂ) (x : Aug ℂ) :
    conjugate A (pack x) = pack (A x) := by
  change pack (A (pack.symm (pack x))) = _
  rw [pack.symm_apply_apply]

def principal : Op := conjugate principalRaw

theorem principal_pack (x : Aug ℂ) : principal (pack x) = pack (J x.1,0,0) :=
  conjugate_pack principalRaw x

theorem principal_selfAdjoint : IsSelfAdjoint principal := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  obtain ⟨x,rfl⟩ := pack.surjective u
  obtain ⟨y,rfl⟩ := pack.surjective v
  change inner ℂ (principal (pack x)) (pack y) = inner ℂ (pack x) (principal (pack y))
  rw [principal_pack, principal_pack, PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_succ, pack, J]
  abel

theorem Fu_add (U : Vec ℂ) (N : ℂ) (f g : Vec ℂ) :
    Fu U N (f+g) = Fu U N f + Fu U N g := by
  funext i
  fin_cases i <;> simp [Fu] <;> ring

theorem augLower_add (a : Base ℂ) (σ : ℂ) (x y : Aug ℂ) :
    a.augLower σ (x+y) = a.augLower σ x + a.augLower σ y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Base.augLower, Prod.fst_add, Prod.snd_add, Fu_add, unmix_add,
      mul_add, add_smul]
    abel
  · simp only [Base.augLower, Prod.fst_add, Prod.snd_add, dot_add]
    ring
  · simp only [Base.augLower, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    ring

def blockRaw (a : Base ℂ) (d σ : ℂ) : Aug ℂ →ₗ[ℂ] Aug ℂ where
  toFun x := d • a.augLower σ x
  map_add' x y := by rw [augLower_add, smul_add]
  map_smul' t x := by rw [a.augLower_smul, smul_comm d t]; rfl

def block (a : Base ℂ) (d σ : ℂ) : Op := conjugate (blockRaw a d σ)

theorem block_pack (a : Base ℂ) (d σ : ℂ) (x : Aug ℂ) :
    block a d σ (pack x) = pack (d • a.augLower σ x) :=
  conjugate_pack (blockRaw a d σ) x

def sigma (a : Base ℝ) (κ : ℝ) := a.toComplex.h/a.toComplex.denom (freq κ)
def clock (a : Base ℝ) (R : ℝ) : ℝ := (a.logRate R)⁻¹
def actual (a : Base ℝ) (R κ : ℝ) := block a.toComplex (clock a R) (sigma a κ)

/-- The reference clock and tilt are one and zero. The reference shear
U may be arbitrary, in particular the exact Taub shear at this time. -/
def reference (U : Vec ℝ) := block (Base.toComplex ⟨U,1,0,0⟩) 1 0

theorem actual_generator (a : Base ℝ) (R κ : ℝ) (x : Aug ℂ) :
    ((Complex.I * (↑(κ*R) : ℂ)) • principal + actual a R κ) (pack x) =
      pack (a.toComplex.augMatched (freq κ) R x) := by
  have H : (clock a R : ℂ) = (a.toComplex.logRate R)⁻¹ := by
    simp [clock, Base.logRate, Base.toComplex, Base.e]
  have hw : Complex.I * (↑(κ*R) : ℂ) = freq κ * R := by
    rw [Complex.ofReal_mul, freq]; ring
  rw [add_apply, smul_apply, principal_pack,
    actual, block_pack, H, hw, Base.augMatched, map_add, ← map_smul]
  simp [sigma, Prod.smul_mk]

end Transition.Uniform
