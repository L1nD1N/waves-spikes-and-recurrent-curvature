module
public import Transition.CenteredBackground
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt

/-! Propagation of the homogeneous constraints. We only differentiate in
the open interval. Continuity up to both endpoints is sufficient. -/

variable {L : ℝ} {A : ℝ → Base ℝ}

private theorem window_const (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hc : ContinuousOn f (window L))
    (hd : ∀ s ∈ source L, HasDerivAt f 0 s) :
    ∀ s ∈ window L, f s = f 0 := by
  have pair {a b : ℝ} (ha : a ∈ window L) (hb : b ∈ window L) (hab : a < b) :
      f b = f a := by
    obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab
      (hc.mono (Icc_subset_Icc ha.1 hb.2))
      (fun s hs => hd s (Ioo_subset_Ioo ha.1 hb.2 hs))
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr hab.ne'))
  have h₀ : (0 : ℝ) ∈ window L := by constructor <;> linarith
  intro s hs
  rcases lt_trichotomy s 0 with hl | rfl | hr
  · exact (pair hs h₀ hl).symm
  · rfl
  · exact pair h₀ hs hr

/-- All solutions with the same scalar rate have the same positive factor. -/
private theorem window_factor (hL : 0 ≤ L) {r : ℝ → ℝ}
    (hr : ContinuousOn r (window L)) :
    ∃ w : ℝ → ℝ, (∀ s, 0 < w s) ∧ ∀ f : ℝ → ℝ, ContinuousOn f (window L) →
      (∀ s ∈ source L, HasDerivAt f (r s * f s) s) →
      ∀ s ∈ window L, f s = f 0 * w s := by
  have hab : -(L+2) ≤ L+2 := by linarith
  let g := fun t => r (projIcc (-(L+2)) (L+2) hab t)
  have hg : Continuous g := hr.domRestrict.comp (LipschitzWith.projIcc hab).continuous
  let w := fun t => exp (∫ s in (0:ℝ)..t, g s)
  have hw (t : ℝ) : HasDerivAt w (exp (∫ s in (0:ℝ)..t, g s) * g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).exp
  have hcw : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hp (s : ℝ) : 0 < w s := exp_pos _
  refine ⟨w, hp, ?_⟩
  intro f hf df s hs
  have hd : ∀ t ∈ source L, HasDerivAt (fun u => f u / w u) 0 t := by
    intro t ht
    have hwt : HasDerivAt w (w t * r t) t := by
      have hh := hw t
      rw [show g t = r t by simp [g, projIcc_of_mem hab (Ioo_subset_Icc_self ht)]] at hh
      exact hh
    apply ((df t ht).fun_div hwt (hp t).ne').congr_deriv
    ring
  have he := window_const hL (hf.div hcw.continuousOn (fun t _ => (hp t).ne')) hd s hs
  apply (div_eq_iff (hp s).ne').mp
  simpa [w] using he

namespace Evolution

private theorem regular {a : Base ℝ} (he : |a.e| < 1) : 1 - a.e ^ 2 ≠ 0 :=
  (sub_pos.mpr (by nlinarith [sq_abs a.e, abs_nonneg a.e] : a.e ^ 2 < 1)).ne'

theorem contM (h : Evolution L A) :
    ContinuousOn (fun s => (A s).M) (window L) := by
  have u := continuousOn_pi.mp h.contU
  have q := ((((u 0).mul (u 0)).add ((u 1).mul (u 1))).add
    ((u 2).mul (u 2))).add ((u 3).mul (u 3))
  exact (continuousOn_const.sub (q.div_const 4)).add (h.contN.div_const 4)

theorem contConstraint (h : Evolution L A) :
    ContinuousOn (fun s => (A s).constraint) (window L) := by
  have u := continuousOn_pi.mp h.contU
  have q := ((((u 0).mul (u 2)).add ((u 1).mul (u 3))).add
    ((u 2).mul (u 0))).add ((u 3).mul (u 1))
  exact (q.div_const 4).sub (h.conte.mul h.contM)

theorem dM (h : Evolution L A) {s : ℝ} (hs : s ∈ source L) (he : |(A s).e| < 1) :
    HasDerivAt (fun t => (A t).M) (A s).Mdot s := by
  have u := hasDerivAt_pi.mp (h.dU s hs he)
  have q := ((((u 0).fun_mul (u 0)).fun_add ((u 1).fun_mul (u 1))).fun_add
    ((u 2).fun_mul (u 2))).fun_add ((u 3).fun_mul (u 3))
  apply (((q.div_const 4).const_sub 1).fun_add ((h.dN s hs he).div_const 4)).congr_deriv
  simp only [Base.Mdot, dot]
  ring

/-- The algebraic constraint rate is the derivative along a clock evolution. -/
theorem dConstraint (h : Evolution L A) {s : ℝ} (hs : s ∈ source L)
    (he : |(A s).e| < 1) :
    HasDerivAt (fun t => (A t).constraint) (((A s).N - 1) * (A s).constraint) s := by
  rw [← (A s).constraint_rate (regular he)]
  have u := hasDerivAt_pi.mp (h.dU s hs he)
  have q := ((((u 0).fun_mul (u 2)).fun_add ((u 1).fun_mul (u 3))).fun_add
    ((u 2).fun_mul (u 0))).fun_add ((u 3).fun_mul (u 1))
  apply ((q.div_const 4).fun_sub ((h.de s hs he).fun_mul (h.dM hs he))).congr_deriv
  simp [Base.constraintDot, dot, J]
  ring

/-- The exceptional VI relation has the same rate as the speed. -/
theorem dVI (h : Evolution L A) {s : ℝ} (hs : s ∈ source L)
    (he : |(A s).e| < 1) :
    HasDerivAt (fun t => (A t).U 2 + (A t).e * ((A t).U 0 + 4))
      ((A s).lam * ((A s).U 2 + (A s).e * ((A s).U 0 + 4))) s := by
  have u := hasDerivAt_pi.mp (h.dU s hs he)
  have hz : (A s).B 2 + (A s).e * (A s).B 0 = (A s).lam * (A s).U 2 :=
    congrFun ((A s).mix_B (regular he)) 2
  apply ((u 2).fun_add ((h.de s hs he).fun_mul ((u 0).add_const 4))).congr_deriv
  linear_combination hz

theorem N_pos (h : Evolution L A) (hL : 0 ≤ L)
    (hsmall : ∀ s ∈ window L, |(A s).e| < 1) (hN : 0 < (A 0).N) :
    ∀ s ∈ window L, 0 < (A s).N := by
  obtain ⟨w, hw, hf⟩ := window_factor hL
    (r := fun s => 2 * (A s).M) (continuousOn_const.mul h.contM)
  have he := hf _ h.contN (fun s hs => by
    apply (h.dN s hs (hsmall s (Ioo_subset_Icc_self hs))).congr_deriv
    ring)
  intro s hs
  rw [he s hs]
  exact mul_pos hN (hw s)

/-- Even when only e = hc and c are evolved, a positive initial speed
forces h to remain equal to its central value. -/
theorem speed_tilt (h : Evolution L A) (hL : 0 ≤ L)
    (hsmall : ∀ s ∈ window L, |(A s).e| < 1) (hc : 0 < (A 0).c) :
    ∀ s ∈ window L, 0 < (A s).c ∧ (A s).h = (A 0).h := by
  obtain ⟨w, hw, hf⟩ := window_factor hL (r := fun s => (A s).lam)
    ((h.contN.div_const 2).sub continuousOn_const)
  have ec := hf _ h.contc fun s hs => h.dc s hs (hsmall s (Ioo_subset_Icc_self hs))
  have ee := hf _ h.conte fun s hs => h.de s hs (hsmall s (Ioo_subset_Icc_self hs))
  intro s hs
  have hp : 0 < (A s).c := (ec s hs).symm ▸ mul_pos hc (hw s)
  refine ⟨hp, mul_right_cancel₀ hp.ne' ?_⟩
  calc
    (A s).h * (A s).c = (A 0).e * w s := ee s hs
    _ = (A 0).h * (A s).c := by rw [ec s hs, Base.e, mul_assoc]

theorem constraint_zero (h : Evolution L A) (hL : 0 ≤ L)
    (hsmall : ∀ s ∈ window L, |(A s).e| < 1) (hC : (A 0).constraint = 0) :
    ∀ s ∈ window L, (A s).constraint = 0 := by
  obtain ⟨w, _, hf⟩ := window_factor hL (r := fun s => (A s).N - 1)
    (h.contN.sub continuousOn_const)
  have he := hf _ h.contConstraint fun s hs =>
    h.dConstraint hs (hsmall s (Ioo_subset_Icc_self hs))
  intro s hs
  rw [he s hs, hC, zero_mul]

theorem vi_zero (h : Evolution L A) (hL : 0 ≤ L)
    (hsmall : ∀ s ∈ window L, |(A s).e| < 1)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) :
    ∀ s ∈ window L, (A s).U 2 + (A s).e * ((A s).U 0 + 4) = 0 := by
  obtain ⟨w, _, hf⟩ := window_factor hL (r := fun s => (A s).lam)
    ((h.contN.div_const 2).sub continuousOn_const)
  have u := continuousOn_pi.mp h.contU
  have he := hf (fun s => (A s).U 2 + (A s).e * ((A s).U 0 + 4))
    ((u 2).add (h.conte.mul ((u 0).add continuousOn_const)))
    (fun s hs => h.dVI hs (hsmall s (Ioo_subset_Icc_self hs)))
  intro s hs
  rw [he s hs, hZ, zero_mul]

/-- Initial twist and speed positivity, the momentum constraint and
the VI relation propagate to the full closed window. -/
theorem onShell (h : Evolution L A) (hL : 0 ≤ L)
    (hsmall : ∀ s ∈ window L, |(A s).e| < 1)
    (hN : 0 < (A 0).N) (hc : 0 < (A 0).c)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) :
    ∀ s ∈ window L, 0 < (A s).N ∧ 0 < (A s).c ∧ (A s).constraint = 0 ∧
      (A s).U 2 + (A s).e * ((A s).U 0 + 4) = 0 :=
  fun s hs => ⟨h.N_pos hL hsmall hN s hs, (h.speed_tilt hL hsmall hc s hs).1,
    h.constraint_zero hL hsmall hC s hs, h.vi_zero hL hsmall hZ s hs⟩

end Evolution

end Transition.Clock
