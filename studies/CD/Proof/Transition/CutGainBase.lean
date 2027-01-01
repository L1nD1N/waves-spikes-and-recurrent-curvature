module
public import Transition.ReturnGain
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.CutGain
open Tilt Gain Wall Complex
open scoped Real

/-! ## Matching the same incoming cut

At z = 1 the four reference coordinates (p, ṗ, zw, ρ/z) equal
(p, ṗ, w, ρ). On the actual background we invert the chart with
these values held fixed and use its first four components.
-/

def cut (L : ℝ) : Vec ℂ :=
  fun i => Wave.data (kappa L) (-L) i

def input (a : Base ℝ) (L : ℝ) : E :=
  WithLp.toLp 2 (a.toComplex.fromCoords (freq (kappa L)) (cut L)).1

theorem data_eq (L : ℝ) :
    let T := taubT (3/2) (-L)
    let S := taubS (3/2) (-L)
    Wave.data (kappa L) (-L) =
      ![-S * Crest.V 1, S * (3/2*T*Crest.V 1 - Crest.Vdot 1),
        3/2*Crest.V 1 - T*Crest.Vdot 1, T*Crest.V 1] := by
  simp only [Wave.data, Wave.seed, initial_frequency, Crest.incoming_eq]

theorem cut_bounds (L : ℝ) : 1/2 ≤ ‖cut L‖ ∧ ‖cut L‖ ≤ 7 := by
  have he : Real.log (kappa L) = -L := Real.log_exp _
  have hb := (Wave.one_pass.1 (kappa L) (Real.exp_pos _)).1
  rw [he] at hb
  have hnorm : ‖cut L‖ = ‖Wave.data (kappa L) (-L)‖ := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      rw [cut, norm_real]
      exact norm_le_pi_norm _ i
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      rw [← norm_real]
      exact norm_le_pi_norm (cut L) i
  rwa [hnorm]

theorem refW_pos (L : ℝ) : 0 < (Uniform.taub (3/2) (-L)) 3 := by
  simp [Uniform.taub, taubS]
  positivity

theorem refW (L : ℝ) :
    (background (-L)).U 3 = ((Uniform.taub (3/2) (-L) 3 : ℝ) : ℂ) := by
  simp [Uniform.taub, background, Wave.bg]

theorem refW_ne (L : ℝ) : (background (-L)).U 3 ≠ 0 := by
  rw [refW]
  exact ofReal_ne_zero.mpr (refW_pos L).ne'

theorem refPivot_ne (L : ℝ) : (background (-L)).pivot ≠ 0 := by
  simpa [Base.pivot, background, Wave.bg, Base.e] using refW_ne L

theorem incoming_eq (L : ℝ) :
    WithLp.toLp 2 ((background (-L)).fromCoords (freq 1) (cut L)).1 = incoming L := by
  let y := Wave.data (kappa L) (-L)
  have hc : cut L = ![(y 0 : ℂ),y 1,(1:ℝ)*(y 2 : ℂ),y 3] := by
    funext j
    fin_cases j <;> simp [cut,y]
  have hc' := Base.taub_coords ((background (-L)).U 0) ((background (-L)).U 3)
    (y 0) (y 1) (y 2) (y 3) 1 (refW_ne L)
  change (background (-L)).fromCoords (freq 1) _ = _ at hc'
  rw [hc, hc']
  change WithLp.toLp 2 _ = WithLp.toLp 2
    (Wave.embed (3/2) (taubS (3/2) (-L)) (waveNumber (kappa L) (-L)) y)
  rw [initial_frequency]
  apply WithLp.ofLp_injective
  funext j
  fin_cases j <;> simp [Wave.embed, background, Wave.bg, add_comm]

/-- Every component of the matched augmented input is recovered
from the chosen f. In particular both constraints hold. -/
theorem recover (a : Base ℝ) (L : ℝ) (hc : a.c ≠ 0)
    (hw : a.toComplex.U 3 ≠ 0) (hv : a.toComplex.pivot ≠ 0) :
    let b := a.toComplex
    let ω := freq (kappa L)
    let m := b.lift ω (input a L).ofLp
    let y := b.augment ω m
    b.lin ω m = 0 ∧ b.Admissible ω y ∧
      y = b.fromCoords ω (cut L) ∧ b.coords y = cut L := by
  let b := a.toComplex
  let ω := freq (kappa L)
  let y := b.fromCoords ω (cut L)
  have hk : kappa L ≠ 0 := (Real.exp_pos _).ne'
  have hn := a.coeff_ne _ hk hc
  have hp := mul_ne_zero (show ω ≠ 0 from mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero)
    (show b.c ≠ 0 from ofReal_ne_zero.mpr hc)
  have had : b.Admissible ω y := b.fromCoords_admissible ω hv _
  have hb : b.read ω y.1 = y.2.1 := by
    have H := had.1
    simp only [Base.balance, Base.lin, mul_zero, sub_zero] at H
    rw [Base.read, div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn)]
    linear_combination -2 * H
  have hq : (y.1 2 + b.e * y.1 0) / (ω*b.c) = y.2.2 := by
    rw [div_eq_iff hp, mul_comm y.2.2]
    exact (sub_eq_zero.mp had.2).symm
  have he : b.augment ω (b.lift ω y.1) = y := by
    rw [Base.augment, b.f_lift, hq]
    simp [Base.b, Base.lift, hb]
  refine ⟨b.lin_lift ω hn _, ?_⟩
  change b.Admissible ω (b.augment ω (b.lift ω y.1)) ∧
    b.augment ω (b.lift ω y.1) = y ∧ b.coords (b.augment ω (b.lift ω y.1)) = cut L
  rw [he]
  exact ⟨had,rfl,b.coords_fromCoords ω hw _⟩

/-! ## Nonvanishing of the chart pivots -/

variable {a : Base ℝ} {L δ : ℝ}

theorem w_lower (hL : 0 ≤ L) :
    3/2 * Real.exp (-(3/2 * L)) ≤ Uniform.taub (3/2) (-L) 3 := by
  change _ ≤ 3/2 * (Real.cosh (3/2 * -L))⁻¹
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_neg, mul_neg, Real.cosh_neg, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le (Real.cosh_pos _)
  rw [Real.cosh_eq]
  have h : Real.exp (-(3/2*L)) ≤ Real.exp (3/2*L) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

theorem pivots (hL : 0 ≤ L) (h : PhysicalGain.Near a (-L) δ)
    (hs : δ * Real.exp (3/2 * L) ≤ 1/4) :
    Real.exp (-(3/2 * L)) ≤ ‖a.toComplex.U 3‖ ∧
    Real.exp (-(3/2 * L)) ≤ ‖a.toComplex.pivot‖ := by
  let V := Uniform.taub (3/2) (-L)
  have hp := h.nonneg
  have hd : δ ≤ 1/4 * Real.exp (-(3/2 * L)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact hs
  have hδ : δ ≤ 1 := by
    have h1 : 1 ≤ Real.exp (3/2 * L) := Real.one_le_exp (by positivity)
    linarith only [hs, le_mul_of_one_le_right hp h1]
  have h3 : |a.U 3 - V 3| ≤ δ := (norm_le_pi_norm (a.U-V) 3).trans h.shear
  have h1 : |a.U 1| ≤ δ := by
    have : |a.U 1 - V 1| ≤ δ := (norm_le_pi_norm (a.U-V) 1).trans h.shear
    simpa [V,Uniform.taub] using this
  have he : |a.e * a.U 1| ≤ δ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.tilt.trans hδ)).trans h1
  have hw : 3/2 * Real.exp (-(3/2 * L)) ≤ V 3 := w_lower hL
  have hv : a.toComplex.pivot = ↑(a.U 3 + a.e * a.U 1) := by
    simp [Base.pivot, Base.toComplex, Base.e]
  rw [hv, norm_real, Real.norm_eq_abs]
  constructor
  · change _ ≤ ‖(a.U 3 : ℂ)‖
    rw [norm_real, Real.norm_eq_abs]
    linarith only [hw, (abs_le.mp h3).1, hd, le_abs_self (a.U 3), hp]
  · linarith only [hw, (abs_le.mp h3).1, hd, (abs_le.mp he).1,
      le_abs_self (a.U 3+a.e*a.U 1)]

end Transition.CutGain
