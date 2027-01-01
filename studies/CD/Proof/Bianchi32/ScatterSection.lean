module
public import Bianchi32.ScatterSectionJet

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Initial and terminal section estimates. Inverting the two frame
identities cancels the small endpoint inner product before estimation. -/

namespace SectionJet

variable {e : Jet} {T p q l h dp dq dl C : ℝ} (s : SectionJet e T p q l h dp dq dl)
include s

theorem recover :
    dp = e.a*√3 ∧ dq = -e.v * gram (wave q) (wave p) * √3 ∧
    dl = l * (e.u + e.v*gram (rot (wave q)) (wave p)) := by
  have hp := s.lam_pos
  have hg := s.inner
  rw [s.angle,s.v,s.u]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem bounds : |dq| ≤ 4*e.b ∧ |dl| ≤ 3*l*e.b := by
  have hu : |e.u| ≤ e.b := le_max_left _ _
  have hv : |e.v| ≤ e.b := le_max_right _ _
  have hb : 0 ≤ e.b := (abs_nonneg _).trans hv
  obtain ⟨_,hg,hr⟩ := section_inner (unit_wave p) (unit_wave q)
  have hs : √3 ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  have hh := hr.trans hs
  obtain ⟨_,hq,hl⟩ := s.recover
  constructor
  · rw [hq,abs_mul,abs_mul,abs_neg,abs_of_pos s.inner,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul (mul_le_mul hv hg s.inner.le hb) hs (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (by ring)
  · rw [hl,abs_mul,abs_of_pos s.lam_pos]
    have hv' := mul_le_mul hv hh (abs_nonneg _) hb
    rw [← abs_mul] at hv'
    have hh' := (abs_add_le _ _).trans (add_le_add hu hv')
    exact (mul_le_mul_of_nonneg_left hh' s.lam_pos.le).trans_eq (by ring)

theorem bound_of_lam (hc : l ≤ C) : |dl| ≤ 3*C*e.b := by
  have hb : 0 ≤ e.b := (abs_nonneg _).trans (le_max_left _ _)
  exact s.bounds.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num)) hb)

theorem terminal (hc : l ≤ 100) : |dq| ≤ 300*e.b ∧ |dl| ≤ 300*e.b := by
  have hb : 0 ≤ e.b := (abs_nonneg _).trans (le_max_left _ _)
  exact ⟨s.bounds.1.trans (by linarith only [hb]),by linarith only [s.bound_of_lam hc]⟩

end SectionJet

variable {f : ℝ → Data} {x T h p₀ q₀ l₀ : ℝ} {p q l : ℝ → ℝ}

theorem section_initial (hf : Smooth f x) (hT : 0 < T)
    (hr : ∀ᶠ y in 𝓝 x, RayAt (f y) T (p₀+y) q₀ l₀ h)
    (hu : Free.Above 11 (jet f x).Y) :
    (jet f x).b = 0 ∧ (jet f x).a = 1/√3 ∧ height (jet f x).U = 0 := by
  have hs := section_hasDeriv hf hT ((hasDerivAt_id' x).const_add p₀)
    (hasDerivAt_const x q₀) (hasDerivAt_const x l₀) hr hu
  exact ⟨by simp [Jet.b,hs.u,hs.v],hs.angle,hs.horizontal⟩

theorem section_terminal (hf : Smooth f x) (hT : 0 < T)
    (hp : DifferentiableAt ℝ p x) (hq : DifferentiableAt ℝ q x) (hl : DifferentiableAt ℝ l x)
    (hr : ∀ᶠ y in 𝓝 x, RayAt (f y) T (p y) (q y) (l y) h)
    (hu : Free.Above 11 (jet f x).Y) (hc : l x ≤ 100) :
    |deriv q x| ≤ 300*(jet f x).b ∧ |deriv l x| ≤ 300*(jet f x).b :=
  (section_jet hf hT hp hq hl hr hu).terminal hc

end Bianchi32.Quant
