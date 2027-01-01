module
public import Transition.PassagePreservePath

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set

/-! Reconstruction along a raw Fourier mode. We keep the time derivative
relative to an arbitrary set, so that one-sided data at a cut suffice. -/

variable {t : ℝ} {S : Set ℝ}

private theorem row_deriv {f g : ℝ → ℂ} {df dg y dy : ℂ}
    (hf : HasDerivWithinAt f df S t) (hg : HasDerivWithinAt g dg S t)
    (hn : g t ≠ 0) (hy : g t * y - f t = 0)
    (hdy : dg * y + g t * dy - df = 0) :
    HasDerivWithinAt (fun s => f s / g s) dy S t := by
  apply (hf.fun_div hg hn).congr_deriv
  rw [div_eq_iff (pow_ne_zero _ hn)]
  linear_combination dg * hy - g t * hdy

private theorem mode_rows {v : ℝ → Mode ℂ} {dv : Mode ℂ}
    (h : HasDerivWithinAt v dv S t) :
    (∀ i, HasDerivWithinAt (fun s => (v s).1 i) (dv.1 i) S t) ∧
    HasDerivWithinAt (fun s => (v s).2.2) dv.2.2 S t := by
  let l := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (Vec ℂ) (ℂ × ℂ))
  exact ⟨hasDerivWithinAt_pi.mp
    ((ContinuousLinearMap.fst ℝ (Vec ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivWithinAt t h),
    l.hasFDerivAt.comp_hasDerivWithinAt t h⟩

/-- The spatial reconstruction equations give precisely the two temporal
equations in the matched clock. Neither derivative requires a positive
lower bound on the magnitude of the frequency. -/
theorem read_deriv {B : ℝ → Base ℂ} {t : ℝ} {S : Set ℝ} {v : ℝ → Mode ℂ} {ω : ℂ}
    (h : MatchedJet B t) (dh : HasDerivAt (fun s => (B s).h) 0 t)
    (hw : ω ≠ 0) (hw' : ω + 3 * (B t).h ≠ 0)
    (hv : HasDerivWithinAt v (scale B t • (B t).rhs ω (v t)) S t) :
    let p := fun s => (B s).pRead ω (v s)
    let q := fun s => (B s).qRead ω (v s) (p s)
    HasDerivWithinAt p (scale B t * Base.pRate (v t)) S t ∧
    HasDerivWithinAt q (scale B t * (B t).qRate (v t) (p t) (q t)) S t := by
  let p := fun s => (B s).pRead ω (v s)
  let q := fun s => (B s).qRead ω (v s) (p s)
  have he := ((B t).recover_iff ω h.speed hw hw' (v t) (p t) (q t)).mpr ⟨rfl, rfl⟩
  have ep := (B t).pError_rate ω h.tilt (v t) (p t)
  have eq := (B t).qError_rate ω h.tilt h.vi (v t) (p t) (q t)
  rw [he.1, mul_zero] at ep
  rw [he.1, he.2, mul_zero, mul_zero, sub_zero] at eq
  obtain ⟨df, dl⟩ := mode_rows hv
  have du (i) := (h.dU i).hasDerivWithinAt (s := S)
  have de := h.de.hasDerivWithinAt (s := S)
  have dc := h.dc.hasDerivWithinAt (s := S)
  have dp : HasDerivWithinAt p (scale B t * Base.pRate (v t)) S t := by
    have d := ((df 2).fun_sub ((du 2).fun_mul dl)).fun_add (de.fun_mul (df 0))
    refine row_deriv d (dc.const_mul ω) (mul_ne_zero hw h.speed) he.1 ?_
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    unfold Base.pErrorDot at ep
    linear_combination scale B t * ep
  refine ⟨dp, ?_⟩
  have d := (((df 3).fun_sub ((du 3).fun_mul dl)).fun_add
    (de.fun_mul (df 1))).fun_sub (((du 3).fun_add (de.fun_mul (du 1))).fun_mul dp)
  have dg := (((dh.hasDerivWithinAt (s := S)).const_mul 3).const_add ω).fun_mul dc
  refine row_deriv d dg (mul_ne_zero hw' h.speed) he.2 ?_
  simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  unfold Base.qErrorDot at eq
  linear_combination scale B t * eq

end Transition.Passage
