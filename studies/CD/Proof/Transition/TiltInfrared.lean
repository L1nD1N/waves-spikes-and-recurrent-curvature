module
public import Transition.TiltInterface
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Module.Prod

@[expose] public section
noncomputable section
namespace Transition.Tilt.Base

/-! # Matched evolution of the augmented variables

After matching the only frequency dependence below principal order is
through σ = h/(iκ+hλ). This factor is uniformly bounded away from λ = 0.
The formula for the lower block extends to arbitrary augmented data. Its
agreement with the phase-transformed system uses both constraints. -/

variable {K : Type*} [Field K] (a : Base K) (ω : K)

def augLower (σ : K) (x : Aug K) : Aug K :=
  let f := x.1
  let b := x.2.1
  (unmix a.e (Fu a.U a.N f) + (a.N*b) • (unmix a.e a.U - σ • a.B),
   -dot a.U f/2 + a.N*(1/2-σ*a.M)*b +
     a.e*(a.e*a.N*b/2 - dot (J a.U+a.e • a.U) f/2)/(1-a.e^2),
   f 0 - a.N*b*σ*(a.U 0+4) + a.e*(f 2+a.e*f 0)/(1-a.e^2))

theorem augLower_smul (σ p : K) (x : Aug K) :
    a.augLower σ (p • x) = p • a.augLower σ x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [augLower, Prod.smul_fst, Prod.smul_snd, Fu_smul, unmix_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [augLower, Prod.smul_fst, Prod.smul_snd, dot_smul, smul_eq_mul]
    ring
  · simp only [augLower, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    ring

variable [CharZero K]

theorem aug_phase (hc : a.c ≠ 0) (hz : a.U 2+a.e*(a.U 0+4) = 0)
    {x : Aug K} (hx : a.Admissible ω x) :
    a.augRate ω x + (ω*a.shiftRate) • x =
      ((ω*a.c/(1-a.e^2)) • J x.1, 0, 0) + a.augLower (a.h/a.denom ω) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [augRate, fRate, augLower, Prod.fst_add, Prod.smul_fst, unmix_add]
    rw [←a.principal]
    funext i
    simp only [unmix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [augRate, bRate, augLower, Prod.snd_add, Prod.fst_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, a.phase_b ω x hx]
    ring
  · simp only [augRate, primitiveRate, augLower, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, a.phase_p ω x hx]
    rw [eq_neg_of_add_eq_zero_left hz]
    unfold e
    rw [div_mul_eq_div_div]
    field_simp
    ring

def augMatched (R : K) (x : Aug K) :=
  ((ω*R) • J x.1, (0:K), (0:K)) + (a.logRate R)⁻¹ • a.augLower (a.h/a.denom ω) x

theorem aug_matched (R p : K) (he : 1-a.e^2 ≠ 0) (hc : a.c ≠ 0) (hR : R ≠ 0)
    (hz : a.U 2+a.e*(a.U 0+4) = 0) {x : Aug K} (hx : a.Admissible ω x) :
    (a.logRate R)⁻¹ • (p • (a.augRate ω x + (ω*a.shiftRate) • x)) =
      a.augMatched ω R (p • x) := by
  rw [a.aug_phase ω hc hz hx, augMatched, a.augLower_smul, smul_add, smul_add]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [logRate, Prod.smul_fst, J_smul, Pi.smul_apply, smul_eq_mul]
    field_simp
  · simp
  · simp

theorem denom_re (a : Base ℝ) (κ : ℝ) :
    (a.toComplex.denom (freq κ)).re = a.h*a.lam := by
  simp [toComplex, freq, denom, lam, div_eq_mul_inv]

/-- No positive lower cutoff on |κ| enters this bound. -/
theorem infrared_bound (a : Base ℝ) (κ δ : ℝ) (hk : κ ≠ 0)
    (hδ : 0 < δ) (hl : δ ≤ |a.lam|) :
    ‖a.toComplex.h / a.toComplex.denom (freq κ)‖ ≤ 1/δ := by
  have H := Complex.abs_re_le_norm (a.toComplex.denom (freq κ))
  rw [denom_re, abs_mul] at H
  have hh : ‖a.toComplex.h‖ = |a.h| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  rw [Complex.norm_div, hh, le_div_iff₀ hδ, div_mul_eq_mul_div,
    div_le_iff₀ (norm_pos_iff.mpr (a.denom_ne κ hk)), one_mul]
  exact (mul_le_mul_of_nonneg_left hl (abs_nonneg _)).trans H

end Transition.Tilt.Base
