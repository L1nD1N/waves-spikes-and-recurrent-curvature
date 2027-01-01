module
public import Transition.ExistBackgroundTilt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Integrating the conformal radius. Extend the right side constantly
past each endpoint so that the primitive is defined on the real line. -/

variable {L : ℝ} {A : ℝ → Base ℝ}

theorem radius_primitive (hL : 0 ≤ L) (hs : Evolution L A)
    (hreg : ∀ t ∈ window L, 3/4 ≤ 1 - (A t).e^2) :
    ∃ R : ℝ → ℝ, Continuous R ∧ R 0 = 1 ∧
      ∀ t ∈ window L, HasDerivAt R (-(A t).c / (1 - (A t).e^2)) t := by
  let f := fun t => -(A t).c / (1 - (A t).e^2)
  have hc : ContinuousOn f (window L) :=
    hs.contc.neg.div (continuousOn_const.sub (hs.conte.pow 2)) fun t ht =>
      (show 0 < 1 - (A t).e^2 by linarith [hreg t ht]).ne'
  have hab : -(L+2) ≤ L+2 := by linarith
  let g := fun t => f (projIcc (-(L+2)) (L+2) hab t)
  have hg : Continuous g := hc.domRestrict.comp (LipschitzWith.projIcc hab).continuous
  let R := fun t => 1 + ∫ s in (0:ℝ)..t, g s
  have hd (t : ℝ) : HasDerivAt R (g t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add 1
  refine ⟨R,continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt,by simp [R],?_⟩
  intro t ht
  have hh := hd t
  rw [show g t = f t by simp [g,projIcc_of_mem hab ht]] at hh
  exact hh

end Transition.Clock
