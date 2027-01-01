module

public import Nonlinear.JointBound
import Mathlib.Analysis.Calculus.MeanValue

/-! A common arc for the resolving pulse. Once the error budget in (15)
is bounded, the same arc works at every terminal time and for every
solution satisfying the hypotheses. The projection in (16) admits a
second cancellation using R² − X² = W². -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers Set

variable (f : Profile) (p : Domain)

def radius := Real.sqrt (X f p ^ 2 + W f p ^ 2)

theorem radius_ge : X f p ≤ radius f p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

variable {f p}

/-- Exact signed product of the two late geodesic parameters. In
particular, no estimate on W/Λ separately from the momentum is needed. -/
theorem projection (hx : 0 < X f p) (hΛ : 0 < Λ f p) :
    W f p / (2 * radius f p * Λ f p) *
      (ω f p - Λ f p * W f p / (radius f p + X f p)) =
    (C f p * momentum f p * ω f p - (radius f p - X f p)) / (2 * radius f p) := by
  have hr := hx.trans_le (radius_ge f p)
  have hc := (C_pos f p).ne'
  have ha := (add_pos hr hx).ne'
  have hw : W f p ^ 2 / (radius f p + X f p) = radius f p - X f p := by
    rw [div_eq_iff ha, mul_comm, ← sq_sub_sq, radius, Real.sq_sqrt (by positivity)]
    ring
  rw [← hw, momentum]
  field_simp

/-- Sufficient condition for (16), valid even when W is not small. -/
theorem separation (hx : 0 < X f p) (hΛ : 0 < Λ f p)
    (hω : |C f p * momentum f p * ω f p| < X f p) :
    |W f p / (2 * radius f p * Λ f p) *
      (ω f p - Λ f p * W f p / (radius f p + X f p))| < 1 / 2 := by
  have hr := radius_ge f p
  have hp := hx.trans_le hr
  rw [projection hx hΛ, abs_div, abs_of_pos (by positivity : 0 < 2 * radius f p),
    div_lt_iff₀ (by positivity : 0 < 2 * radius f p)]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  linarith

/-- Maximum choice of half-width used in the estimate below. -/
def arc (K M : ℝ) := 1 / ((K + 1) * (M + 1))

theorem arc_pos {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) :
    0 < arc K M := by unfold arc; positivity

variable {b K M T : ℝ}

private theorem twist_on_arc (hb : 0 < b) (hM : 0 ≤ M)
    (hh : ∀ θ ∈ Icc (-b) b, SolutionAt f (T,θ))
    (hm : ∀ θ ∈ Icc (-b) b, |slope f (T,θ)| ≤ M)
    (hw : |ω f (T,0)| ≤ b / 12) {θ : ℝ} (hθ : θ ∈ Icc (-b) b) :
    |ω f (T,θ)| ≤ (M + 1) * b := by
  let g := fun u => ω f (T,u)
  have hd : ∀ u ∈ Icc (-b) b, DifferentiableAt ℝ g u :=
    fun u hu => (rates (hh u hu)).so.differentiableAt
  have hder : ∀ u ∈ Icc (-b) b, ‖deriv g u‖ ≤ M := by
    intro u hu
    rw [Real.norm_eq_abs]
    exact hm u hu
  have hz : (0 : ℝ) ∈ Icc (-b) b := ⟨neg_nonpos.mpr hb.le,hb.le⟩
  have h := (convex_Icc (-b) b).norm_image_sub_le_of_norm_deriv_le hd hder hz hθ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) hM)
  change |g θ| ≤ (M + 1) * b
  calc
    _ = |g θ - g 0 + g 0| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (by
      change |g 0| ≤ b / 12 at hw
      linarith only [h',hw,hb])

/-- Equations (15) and (16) on the same fixed interval. K bounds the
explicit integral budget and M bounds the terminal spatial twist slope.
The arc may be chosen before the solution and terminal time. -/
theorem terminal_arc (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hb : 0 < b) (ha : b ≤ arc K M) (ht : 0 ≤ T)
    (h : ∀ θ ∈ Icc (-b) b, ∀ t ∈ Icc 0 T, Smooth f (t,θ))
    (hx : ∀ θ ∈ Icc (-b) b, 1 ≤ X f (T,θ))
    (hc : ∀ θ ∈ Icc (-b) b, C f (T,θ) ≤ 1)
    (ho : ∀ θ ∈ Icc (-b) b, 1 / 3 ≤ slope f (T,θ) ∧ slope f (T,θ) ≤ M)
    (he : ∀ θ ∈ Icc (-b) b, budget f (T,θ) ≤ K)
    (hw : |ω f (T,0)| ≤ b / 12) :
    ∀ θ ∈ Icc (-b) b, |momentum f (T,θ)| ≤ K ∧
      |W f (T,θ) / (2 * radius f (T,θ) * Λ f (T,θ)) *
        (ω f (T,θ) - Λ f (T,θ) * W f (T,θ) / (radius f (T,θ) + X f (T,θ)))| < 1 / 2 := by
  have hh : ∀ u ∈ Icc (-b) b, SolutionAt f (T,u) :=
    fun u hu => (h u hu T (right_mem_Icc.mpr ht)).here
  have hm : ∀ u ∈ Icc (-b) b, |slope f (T,u)| ≤ M := by
    intro u hu
    obtain ⟨h₁,h₂⟩ := ho u hu
    rwa [abs_of_nonneg (by linarith : 0 ≤ slope f (T,u))]
  intro θ hθ
  have hπ := (momentum_bound (p := (T,θ)) ht (h θ hθ) (hx θ hθ)
    (hc θ hθ) (ho θ hθ).1).trans (he θ hθ)
  refine ⟨hπ, separation (zero_lt_one.trans_le (hx θ hθ)) (rates (hh θ hθ)).pos ?_⟩
  have hω := twist_on_arc hb hM hh hm hw hθ
  have hprod : (K + 1) * ((M + 1) * b) ≤ 1 := by
    rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < (K + 1) * (M + 1))).mp ha
  rw [abs_mul, abs_mul, abs_of_pos (C_pos f (T,θ))]
  refine lt_of_lt_of_le ?_ (hx θ hθ)
  calc
    _ ≤ K * ((M + 1) * b) := mul_le_mul
      ((mul_le_of_le_one_left (abs_nonneg _) (hc θ hθ)).trans hπ) hω (abs_nonneg _) hK
    _ < (K + 1) * ((M + 1) * b) :=
      mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
    _ ≤ 1 := hprod

end Nonlinear.Joint
