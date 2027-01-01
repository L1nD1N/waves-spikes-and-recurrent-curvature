module
public import Transition.TiltAugment
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.Tilt.Base

/-! # A four-coordinate chart without inverse frequency

The interface coordinates are p, d, Nw, β. The only required chart
denominators are W and W+εY. The bijection holds even at ω = 0 for
the algebraic augmented constraints, independently of whether that
frequency has an interpretation as a physical quotient. -/

variable {K : Type*} [Field K] (a : Base K) (ω : K)

def pivot := a.U 3+a.e*a.U 1

def yNumerator (p d fw b : K) :=
  (1-a.e^2)*a.U 2*d + (a.U 0+a.e*a.U 2)*ω*a.c*p +
    (a.U 1+a.e*a.U 3)*fw + (2*ω*a.c-a.e*a.N)*b

def coords (x : Aug K) : Vec K :=
  ![x.2.2, x.1 0, x.1 3-a.U 3*x.2.2, (2*x.2.1+a.U 0*x.2.2)/a.U 3]

def fromCoords (t : Vec K) : Aug K :=
  let fw := t 2+a.U 3*t 0
  let b := (a.U 3*t 3-a.U 0*t 0)/2
  (![t 1, -(a.yNumerator ω (t 0) (t 1) fw b)/a.pivot, ω*a.c*t 0-a.e*t 1, fw],
    b, t 0)

variable [CharZero K]

theorem balance_expand (x : Aug K) :
    2*a.balance ω x.1 x.2.1 =
      a.pivot*x.1 1 + a.yNumerator ω x.2.2 (x.1 0) (x.1 3) x.2.1 -
      (a.U 0+a.e*a.U 2)*a.primitive ω x.1 x.2.2 := by
  simp [balance, lin, coeff, dot, J, mix, pivot, yNumerator, primitive]
  ring

omit [CharZero K] in
theorem recover_Z {x : Aug K} (hx : a.Admissible ω x) :
    x.1 2 = ω*a.c*x.2.2 - a.e*x.1 0 := by
  have H := hx.2
  unfold primitive at H
  linear_combination -H

theorem recover_Y (hv : a.pivot ≠ 0) {x : Aug K} (hx : a.Admissible ω x) :
    x.1 1 = -a.yNumerator ω x.2.2 (x.1 0) (x.1 3) x.2.1/a.pivot := by
  have H := a.balance_expand ω x
  rw [hx.1, hx.2] at H
  rw [eq_div_iff hv]
  linear_combination -H

theorem fromCoords_admissible (hv : a.pivot ≠ 0) (t : Vec K) :
    a.Admissible ω (a.fromCoords ω t) := by
  have hp : a.primitive ω (a.fromCoords ω t).1 (a.fromCoords ω t).2.2 = 0 := by
    simp [primitive, fromCoords]
  refine ⟨?_,hp⟩
  have H := a.balance_expand ω (a.fromCoords ω t)
  rw [hp, mul_zero, sub_zero] at H
  have h0 : a.pivot*(a.fromCoords ω t).1 1 +
      a.yNumerator ω (a.fromCoords ω t).2.2 ((a.fromCoords ω t).1 0)
        ((a.fromCoords ω t).1 3) (a.fromCoords ω t).2.1 = 0 := by
    simp [fromCoords, mul_div_cancel₀ _ hv]
  rw [h0] at H
  linear_combination H/2

theorem coords_fromCoords (hw : a.U 3 ≠ 0) (t : Vec K) :
    a.coords (a.fromCoords ω t) = t := by
  funext i
  fin_cases i <;> simp [coords, fromCoords]
  field_simp
  ring

theorem fromCoords_coords (hw : a.U 3 ≠ 0) (hv : a.pivot ≠ 0)
    {x : Aug K} (hx : a.Admissible ω x) : a.fromCoords ω (a.coords x) = x := by
  have hb : (a.U 3*((2*x.2.1+a.U 0*x.2.2)/a.U 3)-a.U 0*x.2.2)/2 = x.2.1 := by
    field_simp
    ring
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i <;> simp [fromCoords, coords, hb]
    · exact (a.recover_Y ω hv hx).symm
    · exact (a.recover_Z ω hx).symm
  · exact hb

/-- Algebraic chart bijection with both augmented constraints imposed. -/
def interface (hw : a.U 3 ≠ 0) (hv : a.pivot ≠ 0) :
    {x : Aug K // a.Admissible ω x} ≃ Vec K where
  toFun x := a.coords x.val
  invFun t := ⟨a.fromCoords ω t, a.fromCoords_admissible ω hv t⟩
  left_inv x := Subtype.ext (a.fromCoords_coords ω hw hv x.property)
  right_inv t := a.coords_fromCoords ω hw t

/-- Taub parity modes in the chart. The input w is the sine amplitude of
exp(P) δQ and B = ρ/z is the transverse primitive. The input frequency
parameter z is κc, where ω = iκ. -/
theorem taub_coords (X W p d w B : ℂ) (z : ℝ) (hw : W ≠ 0) :
    let a : Base ℂ := ⟨![X,0,0,W],1,0,0⟩
    a.fromCoords (freq z) ![p,d,(z : ℂ)*w,B] =
      (![d,-Complex.I*z*B,Complex.I*z*p,W*p+z*w],(W*B-X*p)/2,p) := by
  dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> simp [fromCoords, yNumerator, pivot, e, freq]
    · field_simp
      ring
    all_goals first | (apply Or.inl; ring) | ring
  · simp [fromCoords]
  · simp [fromCoords]

end Transition.Tilt.Base
