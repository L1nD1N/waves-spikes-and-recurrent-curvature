module

public import Repeated.Jets
public import Repeated.Transfer
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace Repeated

open Transition.Tilt BianchiZero BianchiPast BianchiAttractor
open scoped Matrix.Norms.Elementwise

/-! Remove the translation of the spatial origin along the entire background orbit.
Taking the primitive in real scalars makes its phase have unit norm on every cut. -/

def unphase (x : Data) (k s t : ℝ) : ℂ :=
  Complex.exp (-freq k * ((∫ u in s..t, pace (vi (orbit x u)) *
    (tilt (vi (orbit x u))).shiftRate : ℝ) : ℂ))

def raw (x : Data) (k s : ℝ) (v : Wave) (t : ℝ) : Wave :=
  unphase x k s t • (travel x k s t).mulVec v

theorem unphase_norm (x : Data) (k s t : ℝ) : ‖unphase x k s t‖ = 1 := by
  simp [unphase, freq, Complex.norm_exp]

variable {x : Data} {k : ℝ}

theorem raw_self (hx : x ∈ positiveData) (hk : k ≠ 0) (s : ℝ) (v : Wave) :
    raw x k s v s = v := by
  simp [raw, unphase, travel_self hx hk]

private theorem unphase_deriv (hx : x ∈ positiveData) (k s t : ℝ) :
    HasDerivAt (unphase x k s)
      (unphase x k s t * (-freq k * (speed x t * (state x t).shiftRate))) t := by
  let g (u : ℝ) := pace (vi (orbit x u)) * (tilt (vi (orbit x u))).shiftRate
  have hg : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun u => ?_
    have h := interior hx u
    have hd := (d_deriv (x := x) u).continuousAt
    have hc := (a_deriv (x := x) u).continuousAt.div hd h.d.ne'
    have he : ContinuousAt (fun r => (tilt (vi (orbit x r))).e) u :=
      continuousAt_const.mul hc
    exact ((delta_deriv u).continuousAt.div hd h.d.ne').mul
      ((hc.mul he).div (continuousAt_const.sub (he.pow 2)) h.e)
  have hi := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable s t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hcast : (g t : ℂ) = speed x t * (state x t).shiftRate := by
    simp [g, speed, state, bg, Base.shiftRate, Base.toComplex, Base.e]
  rw [← hcast]
  exact (hi.ofReal_comp.const_mul (-freq k)).cexp

theorem raw_deriv (hx : x ∈ positiveData) (hk : k ≠ 0) (s : ℝ) (v : Wave) (t : ℝ) :
    HasDerivAt (raw x k s v) (speed x t • ((state x t).reduced (freq k) (raw x k s v t))) t := by
  apply ((unphase_deriv hx k s t).smul (solution_apply (travel_deriv hx hk s) v t)).congr_deriv
  change unphase x k s t • ((speed x t • generator (state x t) (freq k)).mulVec
    ((travel x k s t).mulVec v)) + _ = _
  rw [Matrix.smul_mulVec, smul_comm (unphase x k s t) (speed x t), ← Matrix.mulVec_smul,
    generator_action _ _ (state_h x t), smul_add, add_assoc, ← mul_smul, ← mul_smul,
    ← add_smul]
  rw [show speed x t * (freq k * (state x t).shiftRate) * unphase x k s t +
    unphase x k s t * (-freq k * (speed x t * (state x t).shiftRate)) = 0 by ring,
    zero_smul, add_zero]
  rfl

end Repeated
