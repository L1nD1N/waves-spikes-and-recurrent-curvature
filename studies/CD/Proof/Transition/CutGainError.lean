module
public import Transition.CutGainBase
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.CutGain
open Tilt Gain Wall Complex Metric
open scoped Real

/-! ## Error of the actual cut

Multiply the difference from the reference f by the actual pivot.
This residual is a polynomial in bounded parameters, including the
combination ωc in place of c. Its uniform estimate therefore costs
only one inverse power of the pivot.
-/

abbrev Param := (Vec ℂ × ℂ × ℂ × ℂ) × Vec ℂ × Vec ℂ

def args (a : Base ℂ) (ω : ℂ) (L : ℝ) : Param :=
  ((a.U,a.e,a.N,ω*a.c),cut L,(incoming L).ofLp)

def residual (p : Param) : Vec ℂ :=
  let U := p.1.1
  let e := p.1.2.1
  let N := p.1.2.2.1
  let z := p.1.2.2.2
  let t := p.2.1
  let f := p.2.2
  let w := t 2 + U 3*t 0
  let b := (U 3*t 3 - U 0*t 0)/2
  let q := U 3 + e*U 1
  let y := (1-e^2)*U 2*t 1 + (U 0+e*U 2)*z*t 0 +
    (U 1+e*U 3)*w + (2*z-e*N)*b
  ![q*(t 1-f 0), -y-q*f 1, q*(z*t 0-e*t 1-f 2), q*(w-f 3)]

def discrepancy (p : Param) : E := WithLp.toLp 2 (residual p)

theorem discrepancy_eq (a : Base ℂ) (ω : ℂ) (L : ℝ) (hv : a.pivot ≠ 0) :
    discrepancy (args a ω L) =
      a.pivot • ((WithLp.toLp 2 (a.fromCoords ω (cut L)).1 : E) - incoming L) := by
  apply WithLp.ofLp_injective
  funext j
  fin_cases j
  · rfl
  · simp [discrepancy, residual, args, Base.fromCoords]
    rw [mul_sub, mul_div_cancel₀ _ hv]
    simp only [Base.pivot, Base.yNumerator]
    ring
  · rfl
  · rfl

theorem discrepancy_ref (L : ℝ) :
    discrepancy (args (background (-L)) (freq 1) L) = 0 := by
  rw [discrepancy_eq _ _ _ (refPivot_ne L), incoming_eq, sub_self, smul_zero]

theorem smooth_discrepancy : ContDiff ℂ 1 discrepancy := by
  have hr : ContDiff ℂ 1 residual := by
    rw [contDiff_pi]
    intro i
    fin_cases i <;> simp [residual] <;> fun_prop
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm.contDiff.comp hr

theorem ref_size (L : ℝ) : ‖args (background (-L)) (freq 1) L‖ ≤ 35 := by
  have hu : ‖(background (-L)).U‖ ≤ 35 := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    have H := (norm_le_pi_norm (Uniform.taub (3/2) (-L)) i).trans (Uniform.taub_le _ _)
    have h : ‖Uniform.taub (3/2) (-L) i‖ ≤ 35 := H.trans (by norm_num)
    have he : (background (-L)).U i = (Uniform.taub (3/2) (-L) i : ℂ) := by
      fin_cases i <;> simp [background, Wave.bg, Uniform.taub]
    rw [he, norm_real]
    exact h
  have hf : ‖(incoming L).ofLp‖ ≤ 35 := by
    rw [pi_norm_le_iff_of_nonempty]
    exact fun i => (PiLp.norm_apply_le (incoming L) i).trans (input_bounds L).2
  simp only [args, Prod.norm_def, max_le_iff]
  refine ⟨⟨hu, ?_, ?_, ?_⟩, (cut_bounds L).2.trans (by norm_num), hf⟩ <;>
    norm_num [background, Wave.bg, Base.e, freq]

variable {a : Base ℝ} {L δ : ℝ}

theorem params_error (h : PhysicalGain.Near a (-L) δ)
    (hc : |a.c / Real.exp (- -L) - 1| ≤ δ) :
    ‖args a.toComplex (freq (kappa L)) L - args (background (-L)) (freq 1) L‖ ≤ δ := by
  have hu : (fun i => (Uniform.taub (3/2) (-L) i : ℂ)) = (background (-L)).U := by
    funext j
    fin_cases j <;> simp [background, Wave.bg, Uniform.taub]
  have H := h.dist (kappa L)
  simp only [Uniform.parameters, Uniform.baseline, Prod.norm_def, max_le_iff,
    Prod.fst_sub, Prod.snd_sub, hu] at H
  have he : ‖a.toComplex.e‖ ≤ δ := by
    simpa [Base.toComplex, Base.e, ← ofReal_mul] using h.tilt
  have hn : ‖a.toComplex.N‖ ≤ δ := by simpa [Base.toComplex] using h.twist
  have hv : freq (kappa L) * a.toComplex.c - freq 1 * (background (-L)).c =
      ((a.c / Real.exp (- -L) - 1 : ℝ) : ℂ) * I := by
    simp [freq, kappa, Real.exp_neg, background, Wave.bg, Base.toComplex, div_eq_mul_inv]
    ring
  simp only [args, Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
  refine ⟨⟨H.1, ?_, ?_, ?_⟩, h.nonneg⟩
  · simpa [background, Wave.bg, Base.e] using he
  · simpa [background, Wave.bg] using hn
  · rw [hv, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
    exact hc

theorem input_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Base ℝ} {L δ : ℝ}, 0 ≤ L →
      PhysicalGain.Near a (-L) δ → |a.c / Real.exp (- -L) - 1| ≤ δ →
      δ * Real.exp (3/2 * L) ≤ 1/4 →
      ‖input a L - incoming L‖ ≤ C * (δ * Real.exp (3/2 * L)) := by
  have hd : ContDiffOn ℝ 1 discrepancy (closedBall (0 : Param) 36) :=
    (smooth_discrepancy.restrict_scalars ℝ).contDiffOn
  obtain ⟨C,hC⟩ := hd.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  refine ⟨C+1, by positivity, ?_⟩
  intro a L δ hL h hc hs
  have hv := (pivots hL h hs).2
  have hn := norm_pos_iff.mp ((Real.exp_pos _).trans_le hv)
  have he := params_error h hc
  have hp := h.nonneg
  have hδ : δ ≤ 1 := by
    have h1 : 1 ≤ Real.exp (3/2 * L) := Real.one_le_exp (by positivity)
    linarith only [hs, le_mul_of_one_le_right hp h1]
  have hr : args (background (-L)) (freq 1) L ∈ closedBall (0 : Param) 36 := by
    rw [mem_closedBall, dist_zero_right]
    exact (ref_size L).trans (by norm_num)
  have ha : args a.toComplex (freq (kappa L)) L ∈ closedBall (0 : Param) 36 := by
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_norm_sub_add _ (args (background (-L)) (freq 1) L)).trans ?_
    linarith only [he, hδ, ref_size L]
  have hb := (hC.norm_sub_le ha hr).trans (mul_le_mul_of_nonneg_left he C.coe_nonneg)
  rw [discrepancy_ref, sub_zero, discrepancy_eq _ _ _ hn, norm_smul] at hb
  have hsmall : Real.exp (-(3/2 * L)) * ‖input a L - incoming L‖ ≤ (C+1) * δ :=
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
      (hb.trans (mul_le_mul_of_nonneg_right (by linarith) hp))
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hsmall
  exact hsmall.trans_eq (by ring)

end Transition.CutGain
