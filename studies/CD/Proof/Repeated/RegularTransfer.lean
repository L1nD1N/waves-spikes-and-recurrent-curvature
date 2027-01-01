module
public import Repeated.Regular
public import Repeated.Transfer

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32
open scoped Matrix.Norms.Elementwise

/-! # Exact transport on cuts at fixed (s,Q)

Both ends use the same group coordinate. The propagation between the cuts
takes place in the four derivative components, so W may vanish in between.
-/

def relBoundary (z : State) : ℂ :=
  let q := vi z
  let a := bg z
  (a.U 3^2+a.e^2*a.U 2^2) * (q.d : ℂ)^2 / (a.U 3 * (q.delta : ℂ)^2)

def relScreen (x : Data) (k t : ℝ) : Mat := relational (bg (orbit x t)) (freq k)
def relMeasured (x : Data) (k s t : ℝ) : Mat := relScreen x k t * travel x k s t
def relTransfer (x : Data) (k s t : ℝ) : Mat := relMeasured x k s t * (relScreen x k s)⁻¹

private theorem relU_cont {z : State} (hΔ : (vi z).delta ≠ 0) (i : Fin 4) :
    ContinuousAt (fun y => (bg y).U i) z := by
  change ContinuousAt (fun y => ((2 * (vi y).num i / (vi y).delta : ℝ) : ℂ)) z
  apply Complex.continuous_ofReal.continuousAt.comp
  refine ContinuousAt.div ?_ ?_ ?_
  · fin_cases i <;> simp [VI.num, vi] <;> fun_prop
  · simp only [VI.delta, vi]
    fun_prop
  · exact hΔ

/-- At a regular limiting cut the boundary factor is continuous and nonzero,
even if the tilt and twist vanish. -/
theorem relBoundary_late {z : State} (hd : (vi z).d ≠ 0) (hΔ : (vi z).delta ≠ 0)
    (hW : (bg z).U 3 ≠ 0) :
    ContinuousAt relBoundary z ∧ relBoundary z ≠ 0 ∧ ContinuousAt (fun y => (bg y).U 3) z := by
  have hw := relU_cont hΔ 3
  have hden := mul_ne_zero hW (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hΔ))
  refine ⟨?_, ?_, hw⟩
  · have hd' : ContinuousAt (fun y => (vi y).d) z :=
      continuousAt_const.sub (continuous_apply 1).continuousAt
    have hδ : ContinuousAt (fun y => (vi y).delta) z :=
      (hd'.pow 2).sub ((continuous_apply 5).continuousAt.pow 2)
    have hc : ContinuousAt (fun y => (bg y).c) z :=
      Complex.continuous_ofReal.continuousAt.comp
        ((continuous_apply 5).continuousAt.div hd' hd)
    have he : ContinuousAt (fun y => (bg y).e) z :=
      (continuousAt_const (y := ((1 : ℝ) : ℂ))).mul hc
    exact (((hw.pow 2).add ((he.pow 2).mul ((relU_cont hΔ 2).pow 2))).mul
      ((Complex.continuous_ofReal.continuousAt.comp hd').pow 2)).div
      (hw.mul ((Complex.continuous_ofReal.continuousAt.comp hδ).pow 2)) hden
  · have hwr : (tilt (vi z)).U 3 ≠ 0 := Complex.ofReal_ne_zero.mp hW
    have hp : 0 < (tilt (vi z)).U 3^2 + (tilt (vi z)).e^2*(tilt (vi z)).U 2^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hwr)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    apply div_ne_zero _ hden
    apply mul_ne_zero _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd))
    simpa [bg, Base.toComplex, Base.e] using Complex.ofReal_ne_zero.mpr hp.ne'

variable {x : Data} {k s t : ℝ}

theorem relBoundary_ne (hx : x ∈ positiveData) (hW : (bg (orbit x t)).U 3 ≠ 0) :
    relBoundary (orbit x t) ≠ 0 :=
  (relBoundary_late (interior hx t).d.ne' (interior hx t).delta.ne' hW).2.1

private theorem relQ_ne (hk : k ≠ 0) : freq k + 3 ≠ 0 := by
  intro h
  exact hk (by simpa [freq] using congrArg Complex.im h)

private theorem relShear {q : VI} (h : Interior q) :
    (tilt q).toComplex.U 2 + (tilt q).toComplex.e*((tilt q).toComplex.U 0+4) = 0 := by
  have hs := q.shear_tilt (c := q.a/q.d) h.c h.d.ne' h.delta.ne'
  rw [h.tilt_eq] at hs
  simpa [Base.toComplex, Base.e, tilt] using congrArg Complex.ofReal hs

theorem relScreen_weight (hx : x ∈ positiveData) (hk : k ≠ 0)
    (hW : (bg (orbit x t)).U 3 ≠ 0) :
    (relScreen x k t).det * weightAt x k t =
      (Real.exp (2*Sclock x t) : ℂ) * relBoundary (orbit x t) /
        (2 * freq k * (freq k+3)) := by
  have h := interior hx t
  have hh : (bg (orbit x t)).h = 1 := by simp [bg, Base.toComplex, tilt]
  have hc : (bg (orbit x t)).c ≠ 0 := Complex.ofReal_ne_zero.mpr h.c
  have ht := (tilt (vi (orbit x t))).toComplex_tilt h.e
  rw [relScreen, relational_det _ _ hh hc ht (freq_ne hk) (E_ne _ hk)
    (relQ_ne hk) hW h.constraint (relShear h)]
  unfold weightAt realWeight relBoundary twistRatio
  unfold bg at hW ⊢
  generalize vi (orbit x t) = q at *
  have hd := D_ne q hk
  have he := E_ne q hk
  have ha := Complex.ofReal_ne_zero.mpr h.a.ne'
  have hu := Complex.ofReal_ne_zero.mpr h.d.ne'
  have hv := Complex.ofReal_ne_zero.mpr h.delta.ne'
  have hw := freq_ne hk
  have hq := relQ_ne hk
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_div,
    show (tilt q).toComplex.c = (q.a:ℂ)/q.d by simp [tilt, Base.toComplex],
    show (tilt q).toComplex.N = (q.N:ℂ) from rfl]
  generalize (tilt q).toComplex.U 3^2 +
    (tilt q).toComplex.e^2*(tilt q).toComplex.U 2^2 = H
  generalize freq k - (q.N:ℂ)/2 = E at he ⊢
  generalize freq k + (tilt q).toComplex.lam = D at hd ⊢
  generalize freq k + 3 = Q at hq ⊢
  field_simp

theorem relMeasured_volume (hx : x ∈ positiveData) (hk : k ≠ 0)
    (hW : (bg (orbit x t)).U 3 ≠ 0) (s : ℝ) :
    (relMeasured x k s t).det = (Real.exp (2*Sclock x t) : ℂ) *
      (relBoundary (orbit x t) / (2 * freq k * (freq k+3) * weightAt x k s)) := by
  rw [relMeasured, Matrix.det_mul, travel_volume hx hk, ← mul_div_assoc,
    relScreen_weight hx hk hW]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem relScreen_ne (hx : x ∈ positiveData) (hk : k ≠ 0)
    (hW : (bg (orbit x t)).U 3 ≠ 0) : (relScreen x k t).det ≠ 0 := by
  apply left_ne_zero_of_mul (b := weightAt x k t)
  rw [relScreen_weight hx hk hW]
  exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (relBoundary_ne hx hW)) (mul_ne_zero (mul_ne_zero two_ne_zero (freq_ne hk)) (relQ_ne hk))

/-- The factor 2ω(ω+3) cancels between any two regular cuts. -/
theorem relTransfer_volume (hx : x ∈ positiveData) (hk : k ≠ 0)
    (hs : (bg (orbit x s)).U 3 ≠ 0) (ht : (bg (orbit x t)).U 3 ≠ 0) :
    (relTransfer x k s t).det = (Real.exp (2*(Sclock x t-Sclock x s)) : ℂ) *
      (relBoundary (orbit x t) / relBoundary (orbit x s)) := by
  have he : (relScreen x k s).det = (relMeasured x k s s).det := by
    rw [relMeasured, travel_self hx hk, mul_one]
  rw [relTransfer, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, he,
    relMeasured_volume hx hk ht, relMeasured_volume hx hk hs, mul_sub, Real.exp_sub,
    Complex.ofReal_div]
  have hw := weight_ne hx hk s
  have hk' := freq_ne hk
  have hq := relQ_ne hk
  have hb := relBoundary_ne hx hs
  have hc := Complex.ofReal_ne_zero.mpr (Real.exp_pos (2*Sclock x s)).ne'
  generalize freq k + 3 = Q at hq ⊢
  field_simp

theorem relTransfer_mul (hx : x ∈ positiveData) (hk : k ≠ 0) {u : ℝ}
    (hu : (bg (orbit x u)).U 3 ≠ 0) (s t : ℝ) :
    relTransfer x k u t * relTransfer x k s u = relTransfer x k s t := by
  have hn := isUnit_iff_ne_zero.mpr (relScreen_ne hx hk hu)
  have he : travel x k u t * travel x k s u = travel x k s t :=
    fund_mul _ (evolution_continuous hx hk) s u t
  unfold relTransfer relMeasured
  simp only [mul_assoc]
  rw [← mul_assoc (relScreen x k u)⁻¹, Matrix.nonsing_inv_mul _ hn, one_mul,
    ← mul_assoc (travel x k u t), he]

end Repeated
