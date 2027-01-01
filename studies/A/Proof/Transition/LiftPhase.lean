module
public import Transition.PassagePhysical
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set Filter
open scoped Topology

/-! Undo the moving spatial translation in the matched time variable.
The reference for its phase is the central cut. The use of a real
primitive makes the unit modulus of the phase explicit. -/

variable {B : ℝ → Base ℂ} {s L : ℝ} {S : Set ℝ}

theorem integrate_cut {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (hL : 0 ≤ L) (s : ℝ) {f : ℝ → F} (h : ContinuousOn f (Icc (-L) L)) :
    ∃ r : ℝ → F, Continuous r ∧ r s = 0 ∧
      ∀ t ∈ Icc (-L) L, HasDerivAt r (f t) t := by
  have hab := neg_le_self hL
  let g := fun t => f (projIcc (-L) L hab t)
  have hg : Continuous g := h.domRestrict.comp (LipschitzWith.projIcc hab).continuous
  let r := fun t => ∫ u in s..t, g u
  have hd (t : ℝ) : HasDerivAt r (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  refine ⟨r,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,by simp [r],?_⟩
  intro t ht
  have hh := hd t
  rw [show g t = f t by simp [g,projIcc_of_mem hab ht]] at hh
  exact hh

theorem MatchedJet.dh (h : MatchedJet B s) :
    HasDerivAt (fun t => (B t).h) 0 s := by
  have hd : HasDerivAt (fun t => (B t).e / (B t).c) 0 s := by
    apply (h.de.fun_div h.dc h.speed).congr_deriv
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [h.dc.continuousAt.eventually_ne h.speed] with t ht
  exact (mul_div_cancel_right₀ (B t).h ht).symm

theorem MatchedJet.scale_cont (h : MatchedJet B s) : ContinuousAt (scale B) s := by
  have hr : ((Real.exp (-s)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hg : ContinuousAt (fun t : ℝ => ((Real.exp (-t)):ℂ)) s := by fun_prop
  exact (h.dc.continuousAt.div ((continuousAt_const.sub
    (h.de.continuousAt.pow 2)).mul hg) (mul_ne_zero h.tilt hr)).inv₀
      (div_ne_zero h.speed (mul_ne_zero h.tilt hr))

theorem MatchedJet.shift_cont (h : MatchedJet B s) :
    ContinuousAt (fun t => (B t).shiftRate) s :=
  (h.dc.continuousAt.mul h.de.continuousAt).div
    (continuousAt_const.sub (h.de.continuousAt.pow 2)) h.tilt

def phase (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-freq κ * (p t : ℂ))

theorem phase_norm (κ : ℝ) (p : ℝ → ℝ) (t : ℝ) : ‖phase κ p t‖ = 1 := by
  simp [phase, freq, Complex.norm_exp]

theorem spatial_translation {D : ℝ → Base ℝ} (hL : 0 ≤ L)
    (hj : ∀ t ∈ Icc (-L) L, MatchedJet (fun t => (D t).toComplex) t) :
    let B := fun t => (D t).toComplex
    ∃ p : ℝ → ℝ, Continuous p ∧ p 0 = 0 ∧ ∀ t ∈ Icc (-L) L,
      HasDerivAt (fun s => (p s : ℂ)) (scale B t * (B t).shiftRate) t := by
  intro B
  let f := fun t => scale B t * (B t).shiftRate
  have hc : ContinuousOn (fun t => (f t).re) (Icc (-L) L) := by
    intro t ht
    exact (Complex.continuous_re.continuousAt.comp
      ((hj t ht).scale_cont.mul (hj t ht).shift_cont)).continuousWithinAt
  obtain ⟨p,hp,hz,hd⟩ := integrate_cut hL 0 hc
  refine ⟨p,hp,hz,fun t ht => ?_⟩
  apply (hd t ht).ofReal_comp.congr_deriv
  have hf : f t = (((D t).logRate (Real.exp (-t)))⁻¹ * (D t).shiftRate : ℝ) := by
    simp [f,B,scale,Base.logRate,Base.toComplex,Base.shiftRate,Base.e]
  change ((f t).re:ℂ) = f t
  rw [hf, Complex.ofReal_re]

theorem admissible_scalar {a : Base ℂ} {ω : ℂ} {x : Aug ℂ}
    (hx : a.Admissible ω x) (r : ℂ) : a.Admissible ω (r • x) := by
  constructor
  · have H := a.lin_smul ω r (x.1,x.2.1,0)
    have h : a.lin ω (x.1,x.2.1,0) = 0 := hx.1
    rw [h,mul_zero] at H
    simpa [Base.balance, Prod.smul_mk] using H
  · have H := hx.2
    simp only [Base.primitive,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Pi.smul_apply] at H ⊢
    linear_combination r*H

theorem unphase {x : ℝ → Aug ℂ} {κ : ℝ} {p : ℝ → ℝ}
    (h : MatchedJet B s)
    (dp : HasDerivAt (fun t => (p t : ℂ)) (scale B s * (B s).shiftRate) s)
    (ha : (B s).Admissible (freq κ) (x s))
    (dx : HasDerivWithinAt x ((B s).augMatched (freq κ) (Real.exp (-s)) (x s)) S s) :
    HasDerivWithinAt (fun t => phase κ p t • x t)
      (scale B s • (B s).augRate (freq κ) (phase κ p s • x s)) S s := by
  have dp' : HasDerivAt (phase κ p)
      (phase κ p s * (-freq κ * (scale B s * (B s).shiftRate))) s :=
    (dp.const_mul _).cexp
  apply (dp'.hasDerivWithinAt.smul dx).congr_deriv
  have hr : ((Real.exp (-s)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have H := (B s).aug_matched (freq κ) _ 1 h.tilt h.speed hr h.vi
    (admissible_scalar ha (phase κ p s))
  rw [one_smul, one_smul] at H
  have he : phase κ p s • (B s).augMatched (freq κ) (Real.exp (-s)) (x s) =
      (B s).augMatched (freq κ) (Real.exp (-s)) (phase κ p s • x s) := by
    simp only [Base.augMatched, Base.augLower_smul, Prod.smul_fst, J_smul, smul_add]
    rw [smul_comm (phase κ p s) ((B s).logRate (Real.exp (-s)))⁻¹]
    congr 1
    rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_comm]
  rw [he, ← H]
  change scale B s • (_ + _) + _ = _
  rw [smul_add, add_assoc, ← mul_smul, ← mul_smul, ← add_smul]
  rw [show scale B s * (freq κ * (B s).shiftRate) * phase κ p s +
    phase κ p s * (-freq κ * (scale B s * (B s).shiftRate)) = 0 by ring,zero_smul, add_zero]

end Transition.Passage
