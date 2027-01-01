module
public import Transition.CrossoverEdge

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! The limiting incoming transformation and the transverse swap.
No scalar asymptotics are assumed in these algebraic identities. -/

def ax (p : Pair) (j : Jet) := -π/2 * (j.val*p.Y.rate - j.rate*p.Y.val)
def bx (p : Pair) (j : Jet) := -π/2 * (p.J.val*j.rate - p.J.rate*j.val)

theorem recover_j {p : Pair} (hp : p.valid) (j : Jet) :
    p.eval (ax p j) (bx p j) = j := by
  have hn := Real.pi_pos
  have ha : ax p j = -bracket p.Y j / wr := by
    unfold ax bracket wr
    field_simp
    ring
  have hb : bx p j = bracket p.J j / wr := by
    unfold bx bracket wr
    field_simp
  rw [ha,hb,Pair.recover hp]

def jump (a b k : ℝ) (c : Coeff) : Coeff :=
  ![c 0-2*a*c 2,c 1-2*b*c 2,c 2,c 3+2*(a*c 1-b*c 0)-k*c 2]

def undo (a b k : ℝ) := jump (-a) (-b) (-k)

theorem jump_form (a b k : ℝ) (c t : Coeff) :
    form (jump a b k c) (jump a b k t) = form c t := by
  simp [form,jump]
  ring

theorem jump_undo (a b k : ℝ) (c : Coeff) :
    jump a b k (undo a b k c) = c := by
  ext i
  fin_cases i <;> simp [jump,undo]
  ring

theorem undo_jump (a b k : ℝ) (c : Coeff) :
    undo a b k (jump a b k c) = c := by
  ext i
  fin_cases i <;> simp [jump,undo]
  ring

theorem jump_inverse (a b k : ℝ) : (columns (jump a b k))⁻¹ = columns (undo a b k) := by
  have hi : columns (jump a b k) * columns (undo a b k) = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro c
    rw [←Matrix.mulVec_mulVec,undo,columns_mulVec (jump_form _ _ _),
      columns_mulVec (jump_form _ _ _),Matrix.one_mulVec]
    exact jump_undo a b k c
  exact Matrix.inv_eq_right_inv hi

/-- Equation (9), with χ = 0. -/
def horizon (m : ℝ) (p : Pair) (j : Jet) :=
  jump (ax p j) (bx p j) (π*m*j.val^2)

theorem eq9 (m : ℝ) (p : Pair) (j y : Jet) :
    edge false m 0 p (inPair m 0 j y) = horizon m p j := by
  ext c i
  fin_cases i <;>
    simp [edge,inPair,crossU,crossV,offset,horizon,jump,ax,bx,sign,th,d,Pair.eval] <;> ring

def star (m C : ℝ) := 1/(π*m*C)

def outgoing (m C : ℝ) := shear (2*C) (π*m*C^2)

def low (m C : ℝ) (c : Coeff) : Coeff :=
  ![c 0+4*c 1/(π*m)-2*C*c 3,c 1,-(π*m*C^2)*c 3,
    c 3-2*star m C*c 1+π*m*(star m C)^2*c 2]

/-- Equation (11) as an identity on all four coefficients. -/
theorem eq11 {m C : ℝ} (hm : m ≠ 0) (hC : C ≠ 0) (c : Coeff) :
    outgoing m C (undo (star m C) 0 (π*m*(star m C)^2) c) = low m C c := by
  have hp := Real.pi_pos
  ext i
  fin_cases i <;> simp [low,outgoing,undo,jump,star,shear] <;> field_simp <;> ring

theorem low_form {m C : ℝ} (hm : m ≠ 0) (hC : C ≠ 0) (c t : Coeff) :
    form (low m C c) (low m C t) = form c t := by
  rw [←eq11 hm hC,←eq11 hm hC,outgoing,shear_form,undo,jump_form]

theorem low_matrix {m C : ℝ} (hm : m ≠ 0) (hC : C ≠ 0) :
    columns (outgoing m C) *
      (columns (jump (star m C) 0 (π*m*(star m C)^2)))⁻¹ = columns (low m C) := by
  rw [jump_inverse]
  apply Matrix.ext_iff_mulVec.mpr
  intro c
  rw [←Matrix.mulVec_mulVec,columns_mulVec (low_form hm hC),←eq11 hm hC,
    outgoing,undo,columns_mulVec (jump_form _ _ _),columns_mulVec (shear_form _ _)]

end Transition.Crossover
