module
public import Bianchi32.QuantArc
public import Mathlib.Analysis.Calculus.Darboux

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport

theorem arc_of_abs {O : Set Data} {K : ℕ} {c : Center} {T r R C : ℝ} {p q l : ℝ → ℝ} {f : ℝ → Data}
    (hK : 0 < K) (hT : (K:ℝ) < T) (hr : 0 < r) (hR : 0 < R) (hC : 1 ≤ C)
    (h0 : p 0 = c 0 ∧ q 0 = c 1 ∧ l 0 = c 2)
    (hf : ContinuousOn f (Icc (-r) r))
    (hs : ∀ x ∈ Icc (-r) r, LateState O K (f x) ∧ RayAt (f x) T (p x) (q x) (l x) (c 3))
    (hd : ∀ x ∈ Icc (-r) r, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ l x ∧
      2*R ≤ r * |deriv p x| ∧ |deriv q x| ≤ C * (3/4)^K * |deriv p x| ∧ |deriv l x| ≤ C * (3/4)^K * |deriv p x|) :
    Nonempty (Arc O K c (1000*C) R) := by
  have h0m : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hne : ∀ x ∈ Icc (-r) r, deriv p x ≠ 0 := by
    intro x hx hpx
    obtain ⟨_, _, _, hbd, _, _⟩ := hd x hx
    rw [hpx, abs_zero, mul_zero] at hbd
    linarith
  have h0_not_mem : (0 : ℝ) ∉ deriv p '' Icc (-r) r :=
    fun ⟨x, hx, hpx⟩ => hne x hx hpx
  have hord : OrdConnected (deriv p '' Icc (-r) r) :=
    Set.OrdConnected.image_deriv ordConnected_Icc fun x hx => (hd x hx).1
  rcases lt_trichotomy (deriv p 0) 0 with hneg | hzero | hpos
  · have hmem : ∀ x ∈ Icc (-r) r, -x ∈ Icc (-r) r := fun x hx =>
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hcomp_neg : ∀ {g : ℝ → ℝ} {g' : ℝ} (x : ℝ), HasDerivAt g g' (-x) →
        HasDerivAt (fun t => g (-t)) (-g') x := by
      intro g g' x h
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff] at h ⊢
      intro ε hε
      refine (((continuous_neg : Continuous fun t : ℝ => -t).tendsto x).eventually (h hε)).mono
        fun t ht => ?_
      simp only [smul_eq_mul] at ht ⊢
      have h1 : -t - -x = -(t - x) := by ring
      have h2 : (-(t - x)) * g' = (t - x) * (-g') := by ring
      rw [h1, norm_neg, h2] at ht
      exact ht
    have h0' : p (-0) = c 0 ∧ q (-0) = c 1 ∧ l (-0) = c 2 := by
      rw [neg_zero]
      exact h0
    have hf' : ContinuousOn (fun t => f (-t)) (Icc (-r) r) :=
      hf.comp (continuous_neg : Continuous fun t : ℝ => -t).continuousOn fun x hx => hmem x hx
    have hs' : ∀ x ∈ Icc (-r) r,
        LateState O K (f (-x)) ∧ RayAt (f (-x)) T (p (-x)) (q (-x)) (l (-x)) (c 3) :=
      fun x hx => hs (-x) (hmem x hx)
    exact arc_of_direct (p := fun t => p (-t)) (q := fun t => q (-t)) (l := fun t => l (-t))
      (f := fun t => f (-t)) hK hT hr hR hC h0' hf' hs' fun x hx => by
      have hx' := hmem x hx
      have hpneg : deriv p (-x) < 0 := by
        rcases lt_trichotomy (deriv p (-x)) 0 with h | h | h
        · exact h
        · exact False.elim (hne (-x) hx' h)
        · exact False.elim (h0_not_mem (hord.out (mem_image_of_mem (deriv p) h0m)
            (mem_image_of_mem (deriv p) hx') ⟨hneg.le, h.le⟩))
      obtain ⟨hdp, hdq, hdl, hbd, hqbd, hlbd⟩ := hd (-x) hx'
      have hp' := hcomp_neg x hdp.hasDerivAt
      have hq' := hcomp_neg x hdq.hasDerivAt
      have hl' := hcomp_neg x hdl.hasDerivAt
      rw [abs_of_neg hpneg] at hbd hqbd hlbd
      refine ⟨hp'.differentiableAt, hq'.differentiableAt, hl'.differentiableAt, ?_, ?_, ?_⟩
      · rw [hp'.deriv]; exact hbd
      · rw [hq'.deriv, abs_neg, hp'.deriv]; exact hqbd
      · rw [hl'.deriv, abs_neg, hp'.deriv]; exact hlbd
  · exact False.elim (hne 0 h0m hzero)
  · exact arc_of_direct hK hT hr hR hC h0 hf hs fun x hx => by
      have hpx : 0 < deriv p x := by
        rcases lt_trichotomy (deriv p x) 0 with h | h | h
        · exact False.elim (h0_not_mem (hord.out (mem_image_of_mem (deriv p) hx)
            (mem_image_of_mem (deriv p) h0m) ⟨h.le, hpos.le⟩))
        · exact False.elim (hne x hx h)
        · exact h
      obtain ⟨hdp, hdq, hdl, hbd, hqbd, hlbd⟩ := hd x hx
      rw [abs_of_pos hpx] at hbd hqbd hlbd
      exact ⟨hdp, hdq, hdl, hbd, hqbd, hlbd⟩

end Bianchi32.Quant
