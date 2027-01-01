module
public import Transition.TiltMode
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.Tilt.Base

/-! # Exact four-dimensional quotient and principal part

The constraints determine g in the representative l = 0. The representative
itself need not solve the six-dimensional evolution, as the subtracted line
coefficient is time dependent. Its derivative provides the correction term.
-/

variable {K : Type*} [Field K] (a : Base K) (ω : K)

def f (m : Mode K) := m.1 - (m.2.2/a.denom ω) • (a.h • a.B)
def b (m : Mode K) := m.2.1 - (m.2.2/a.denom ω)*(a.h*a.M)
def remove (m : Mode K) := m - (m.2.2/a.denom ω) • a.line ω

def read (z : Vec K) := -dot a.U (J (mix a.e z))/(2*a.coeff ω)
def lift (z : Vec K) : Mode K := (z, a.read ω z, 0)

def lower (z : Vec K) :=
  unmix a.e (Fu a.U a.N z) +
  (a.N*a.read ω z) • (unmix a.e a.U - (a.h/a.denom ω) • a.B)
def reduced (z : Vec K) :=
  unmix a.e ((ω*a.c) • J z) + a.lower ω z

/-- First variation of f in time. The derivative of the denominator is hNM. -/
def fDot (m dm : Mode K) :=
  (dm.1 - (m.2.2/a.denom ω) • (a.h • a.Bdot)) -
  ((dm.2.2 - (m.2.2/a.denom ω)*(a.h*a.N*a.M))/a.denom ω) • (a.h • a.B)

theorem remove_eq (hd : a.denom ω ≠ 0) (m : Mode K) :
    a.remove ω m = (a.f ω m, a.b ω m, 0) := by
  simp only [remove, line, f, b, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self, and_self]

theorem f_lift (z : Vec K) : a.f ω (a.lift ω z) = z := by
  simp [f, lift]

theorem f_line (hd : a.denom ω ≠ 0) (r : K) :
    a.f ω (r • a.line ω) = 0 := by
  simp [f, line, hd]

theorem f_remove (hd : a.denom ω ≠ 0) (m : Mode K) (r : K) :
    a.f ω (m - r • a.line ω) = a.f ω m := by
  funext i
  simp only [f, line, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    sub_div, mul_div_cancel_right₀ _ hd, Pi.smul_apply, Pi.sub_apply]
  ring

theorem lower_smul (t : K) (z : Vec K) : a.lower ω (t • z) = t • a.lower ω z := by
  simp only [lower, read, Fu_smul, unmix_smul, mix_smul, J_smul, dot_smul, smul_add]
  rw [smul_smul]
  congr 2
  ring

variable [CharZero K]

theorem lin_lift (hD : a.coeff ω ≠ 0) (z : Vec K) : a.lin ω (a.lift ω z) = 0 := by
  simp only [lin, lift, read, mul_zero, sub_zero]
  field_simp
  ring

theorem lin_remove (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0) (m : Mode K) :
    a.lin ω (a.remove ω m) = a.lin ω m := by
  rw [remove, a.lin_sub, a.lin_smul, a.lin_line ω he, hc, mul_zero, mul_zero, sub_zero]

theorem b_eq_read (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0)
    (hd : a.denom ω ≠ 0) (hD : a.coeff ω ≠ 0) {m : Mode K} (hm : a.lin ω m = 0) :
    a.b ω m = a.read ω (a.f ω m) := by
  have H := (a.lin_remove ω he hc m).trans hm
  rw [a.remove_eq ω hd] at H
  simp only [lin, mul_zero, sub_zero] at H
  unfold read
  apply (eq_div_iff (mul_ne_zero (show (2 : K) ≠ 0 by norm_num) hD)).2
  linear_combination 2*H

/-- Every constrained mode differs by a gauge line from the canonical lift. -/
theorem remove_lift (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0)
    (hd : a.denom ω ≠ 0) (hD : a.coeff ω ≠ 0) {m : Mode K} (hm : a.lin ω m = 0) :
    a.remove ω m = a.lift ω (a.f ω m) := by
  rw [a.remove_eq ω hd, a.b_eq_read ω he hc hd hD hm]
  rfl

theorem f_zero_iff (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0)
    (hd : a.denom ω ≠ 0) (hD : a.coeff ω ≠ 0) {m : Mode K} (hm : a.lin ω m = 0) :
    a.f ω m = 0 ↔ ∃ r : K, m = r • a.line ω := by
  constructor
  · intro hf
    have H := a.remove_lift ω he hc hd hD hm
    rw [hf] at H
    have h0 : a.lift ω 0 = 0 := by simp [lift, read, mix, J, dot, Prod.ext_iff]
    exact ⟨_, sub_eq_zero.mp (H.trans h0)⟩
  · rintro ⟨r,rfl⟩
    exact a.f_line ω hd r

omit [CharZero K] in
theorem fDot_eq (m : Mode K) :
    a.fDot ω m (a.rhs ω m) =
      (a.rhs ω (a.remove ω m)).1 -
      ((a.rhs ω (a.remove ω m)).2.2/a.denom ω) • (a.h • a.B) := by
  rw [remove, a.rhs_sub, a.rhs_smul, a.rhs_line]
  rfl

omit [CharZero K] in
theorem reduced_eq (z : Vec K) :
    (a.rhs ω (a.lift ω z)).1 -
      ((a.rhs ω (a.lift ω z)).2.2/a.denom ω) • (a.h • a.B) = a.reduced ω z := by
  funext i
  simp only [rhs, lift, forcing, reduced, lower, mul_zero, zero_smul, sub_zero, unmix_add,
    unmix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Elimination of the linear constraint and the spatial relabeling mode
gives a closed four-component ODE. Both denominators must be nonzero. -/
theorem quotient_rate (he : 1-a.e^2 ≠ 0) (hc : a.constraint = 0)
    (hd : a.denom ω ≠ 0) (hD : a.coeff ω ≠ 0) {m : Mode K} (hm : a.lin ω m = 0) :
    a.fDot ω m (a.rhs ω m) = a.reduced ω (a.f ω m) := by
  rw [a.fDot_eq, a.remove_lift ω he hc hd hD hm, a.reduced_eq]

end Transition.Tilt.Base
