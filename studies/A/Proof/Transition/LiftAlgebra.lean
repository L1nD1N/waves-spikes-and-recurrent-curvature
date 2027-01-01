module
public import Transition.PassagePreserveRates

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt

/-! # Restoring the spatial gauge component

The augmented data retain the primitive p, while the full six-mode data
retain the variation of log c. The scalar r is the coefficient of the
spatial gauge line. Its time derivative is N b / (ω + h λ).
-/

def rep (x : Aug ℂ) : Mode ℂ := (x.1,x.2.1,0)

def restore (a : Base ℂ) (ω : ℂ) (x : Aug ℂ) (r : ℂ) : Mode ℂ :=
  rep x + r • a.line ω

/-- The derivative of the lift includes the motion of the gauge line and
the derivative of its coefficient. This identity holds off constraint. -/
theorem restore_rate (a : Base ℂ) (ω : ℂ) (x : Aug ℂ) (r : ℂ) (hd : a.denom ω ≠ 0) :
    rep (a.augRate ω x) + ((a.N*x.2.1)/a.denom ω) • a.line ω + r • a.lineDot =
      a.rhs ω (restore a ω x r) := by
  have H := a.rhs_sub ω (restore a ω x r) (r • a.line ω)
  rw [restore, add_sub_cancel_right, a.rhs_smul, a.rhs_line] at H
  rw [restore, ← eq_sub_iff_add_eq, ← H, ← eq_sub_iff_add_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [rep, Base.augRate, Base.fRate, Base.rhs, Base.forcing, Base.line,
      Prod.fst_sub, Prod.smul_fst, mul_zero, zero_smul, sub_zero]
  · simp only [rep, Base.augRate, Base.bRate, Base.rhs, Base.line, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp [rep, Base.rhs, Base.line, hd]

/-- Every scalar gauge coefficient gives a constrained mode with exactly
the prescribed augmented coordinates. -/
theorem restore_eq (a : Base ℂ) (ω : ℂ) (x : Aug ℂ) (r : ℂ)
    (he : 1 - a.e^2 ≠ 0) (hc : a.c ≠ 0) (hw : ω ≠ 0) (hC : a.constraint = 0)
    (hd : a.denom ω ≠ 0) (hx : a.Admissible ω x) :
    a.lin ω (restore a ω x r) = 0 ∧ a.augment ω (restore a ω x r) = x := by
  have hr : a.remove ω (restore a ω x r) = rep x := by
    have H : (restore a ω x r).2.2 / a.denom ω = r := by
      simp [restore, rep, Base.line, hd]
    rw [Base.remove, H, restore, add_sub_cancel_right]
  obtain ⟨hl,ha⟩ := a.augment_section ω hc hw hx
  constructor
  · rw [← a.lin_remove ω he hC, hr]
    exact hl
  · have H := (a.remove_eq ω hd (restore a ω x r)).symm.trans hr
    have hf := congrArg Prod.fst H
    have hb := congrArg (fun y : Mode ℂ => y.2.1) H
    change a.f ω (restore a ω x r) = x.1 at hf
    change a.b ω (restore a ω x r) = x.2.1 at hb
    rw [Base.augment, hf, hb]
    simpa [Base.augment, Base.f, Base.b] using ha

end Transition.Passage
