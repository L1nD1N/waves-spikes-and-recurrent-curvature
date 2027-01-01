module
public import Transition.TiltRecover

@[expose] public section
noncomputable section
namespace Transition.Tilt

/-! # Augmenting by the two primitives

The augmented coordinates are (f,b,p) with b = δμ in the l = 0 representative
and p = δP in the same representative. The constraints relate b,p to f.
Keeping them separate removes both bare inverse powers of the frequency
from the evolution. The remaining factor h/(ω+hλ) is treated separately. -/

abbrev Aug (K : Type*) := Vec K × K × K

namespace Base
variable {K : Type*} [Field K] (a : Base K) (ω : K)

def balance (f : Vec K) (b : K) := a.lin ω (f,b,0)
def primitive (f : Vec K) (p : K) := ω*a.c*p - (f 2+a.e*f 0)
def Admissible (x : Aug K) := a.balance ω x.1 x.2.1 = 0 ∧ a.primitive ω x.1 x.2.2 = 0

def augment (m : Mode K) : Aug K :=
  (a.f ω m, a.b ω m, (a.f ω m 2+a.e*a.f ω m 0)/(ω*a.c))

def fRate (f : Vec K) (b : K) :=
  unmix a.e ((ω*a.c) • J f + Fu a.U a.N f + (a.N*b) • a.U) -
  (a.N*b/a.denom ω) • (a.h • a.B)

def bRate (f : Vec K) (b : K) :=
  -dot a.U f/2 + a.N*(1/2-a.h*a.M/a.denom ω)*b

def primitiveRate (f : Vec K) (b : K) :=
  f 0 + a.N*b*a.U 2/(a.c*a.denom ω)

def bDot (m dm : Mode K) :=
  dm.2.1 - (m.2.2/a.denom ω)*(a.h*a.Mdot)
    - ((dm.2.2-(m.2.2/a.denom ω)*(a.h*a.N*a.M))/a.denom ω)*(a.h*a.M)

def primitiveDot (f df : Vec K) :=
  (df 2 + a.e*(a.lam*f 0 + df 0) - a.lam*(f 2 + a.e*f 0))/(ω*a.c)

def augRate (x : Aug K) : Aug K :=
  (a.fRate ω x.1 x.2.1, a.bRate ω x.1 x.2.1, a.primitiveRate ω x.1 x.2.1)

def augDot (m dm : Mode K) : Aug K :=
  (a.fDot ω m dm, a.bDot ω m dm, a.primitiveDot ω (a.f ω m) (a.fDot ω m dm))

theorem fDot_rate (hd : a.denom ω ≠ 0) (m : Mode K) :
    a.fDot ω m (a.rhs ω m) = a.fRate ω (a.f ω m) (a.b ω m) := by
  rw [a.fDot_eq, a.remove_eq ω hd]
  simp only [rhs, forcing, fRate, mul_zero, zero_smul, sub_zero]

theorem bDot_rate (hd : a.denom ω ≠ 0) (m : Mode K) :
    a.bDot ω m (a.rhs ω m) = a.bRate ω (a.f ω m) (a.b ω m) := by
  have H : a.bDot ω m (a.rhs ω m) =
      (a.rhs ω (a.remove ω m)).2.1 -
      ((a.rhs ω (a.remove ω m)).2.2/a.denom ω)*(a.h*a.M) := by
    rw [remove, a.rhs_sub, a.rhs_smul, a.rhs_line]
    rfl
  rw [H, a.remove_eq ω hd]
  simp only [rhs, bRate]
  ring

theorem primitiveDot_rate (he : 1-a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hw : ω ≠ 0) (f : Vec K) (b : K) :
    a.primitiveDot ω f (a.fRate ω f b) = a.primitiveRate ω f b := by
  have H := congrFun (show mix a.e (a.fRate ω f b) =
      (ω*a.c) • J f + Fu a.U a.N f + (a.N*b) • a.U -
      (a.N*b/a.denom ω) • (a.h • F a.U a.N) by
        rw [fRate, mix_sub, mix_unmix _ _ he, mix_smul, mix_smul, a.mix_B he]) 2
  simp [mix, J, Fu, F] at H
  unfold primitiveDot primitiveRate
  rw [div_eq_iff (mul_ne_zero hw hc)]
  have hh : a.denom ω = ω+a.h*a.lam := rfl
  rw [show (a.fRate ω f b) 2 + a.e*(a.lam*f 0 + (a.fRate ω f b) 0) =
    ((a.fRate ω f b) 2 + a.e*(a.fRate ω f b) 0) + a.e*a.lam*f 0 by ring, H]
  field_simp
  rw [hh]
  unfold lam
  ring

/-- Elimination at the level of first jets. No momentum equation is
needed for this derivative identity. -/
theorem augmented_rate (he : 1-a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hw : ω ≠ 0) (m : Mode K) :
    a.augDot ω m (a.rhs ω m) = a.augRate ω (a.augment ω m) := by
  rw [augDot, a.fDot_rate ω hd, a.bDot_rate ω hd, a.primitiveDot_rate ω he hd hc hw]
  rfl

variable [CharZero K]

theorem admissible_augment (he : 1-a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hw : ω ≠ 0) (hC : a.constraint = 0) {m : Mode K} (hm : a.lin ω m = 0) :
    a.Admissible ω (a.augment ω m) := by
  constructor
  · have H := (a.lin_remove ω he hC m).trans hm
    rw [a.remove_eq ω hd] at H
    exact H
  · simp only [augment, primitive, mul_div_cancel₀ _ (mul_ne_zero hw hc), sub_self]

omit [CharZero K] in
theorem phase_p (x : Aug K) (hx : a.Admissible ω x) :
    ω*a.shiftRate*x.2.2 = a.e*(x.1 2+a.e*x.1 0)/(1-a.e^2) := by
  have hp := sub_eq_zero.mp hx.2
  rw [←hp,shiftRate]
  ring

theorem phase_b (x : Aug K) (hx : a.Admissible ω x) :
    ω*a.shiftRate*x.2.1 =
      a.e*(a.e*a.N*x.2.1/2-dot (J a.U+a.e • a.U) x.1/2)/(1-a.e^2) := by
  have H := hx.1
  simp only [balance, lin, mul_zero, sub_zero, coeff, mix, J_add, J_smul, J_J,
    dot_add, dot_smul] at H
  rw [dot_comm _ x.1, dot_add, dot_smul, dot_comm x.1 a.U,
    dot_comm x.1 (J a.U), dot_J, shiftRate]
  linear_combination a.e/(1-a.e^2)*H

end Base
end Transition.Tilt
