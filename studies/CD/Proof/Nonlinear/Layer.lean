module

public import Nonlinear.LayerIntegral
public import Nonlinear.LayerKernel
public import Nonlinear.LayerTrajectory
public import Nonlinear.LayerWidth
import Mathlib.Tactic.Ring

/-! Entry points for modulation and scalar pulse identities.

* The actual equations enter through Jet. Column is an auxiliary linear
  system. The reconstruction theorem uses initial alignment of this
  column, without any later sign restriction on X. The three drifts are
  given by modulation and modulation_integral.
* The scalar model is constructed by inverting the phase. It obeys the
  reflection, peak, width and normalized kernel laws exactly. The actual
  perturbed scalar balance is perturbed_law.
* No spatial norm estimate, PDE existence theorem, or estimate relating
  the scalar model to spacetime curvature is asserted here. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Set

/-- An interior state is represented on its instantaneous scalar
trajectory. Its incoming root and clock are allowed to move. -/
theorem Point.Interior.represent {p : Point} (h : p.Interior) (hm : p.m < 1)
    {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    ∃ r, Trajectory p.m p.M r ∧
      r (t - (log (1/ε) - p.clock ε t) / p.q) = p.R := by
  have pair : Pair p.m p.M := ⟨h.m_pos, hm, h.product⟩
  obtain ⟨r, hr, _⟩ := pair.trajectory
  refine ⟨r, hr, ?_⟩
  have ht : t - (log (1/ε) - p.clock ε t) / p.q = time p.m p.M p.R := by
    rw [p.time_phase, log_div one_ne_zero hε.ne', log_one, Point.clock]
    have hq : 0 < p.q := pair.q_pos
    rw [sub_eq_iff_eq_add', ← add_div, eq_div_iff hq.ne']
    ring
  rw [ht]
  exact hr.inverse ⟨h.lower, h.upper⟩

namespace Trajectory
variable {m M : ℝ} {r : ℝ → ℝ} (h : Trajectory m M r)
include h

theorem pulse (s t : ℝ) :
    Pulse r (fun u => ∫ v in s..u, r v) m M s t :=
  ⟨h.pair, fun u _ => h.pair.pos.trans (h.inside u).1, fun u _ => h.radial u,
    fun u _ => (h.continuous.integral_hasStrictDerivAt s u).hasDerivAt⟩

/-- The level and logarithmic gradient changes in this formula are the
model quantities. The radius is normalized at its unique crossing of 1. -/
theorem gradient_law (t : ℝ) :
    let s := time m M 1
    let G := ∫ v in s..t, r v
    exp (2 * (G - (t-s))) = kernel m M ((m+M+2) * G) := by
  simpa only [intervalIntegral.integral_same, sub_zero] using
    (h.pulse (time m M 1) t).gradient_law h.center

theorem width_bound {Γ : ℝ → ℝ} {D E s t : ℝ}
    (hD : 0 < D) (herr : |(Γ t - Γ s) - (∫ v in s..t, r v)| ≤ E) :
    |log (1 / width Γ D t) - log (1 / width Γ D s) - twoSlopes m M (t - s)| ≤
      E + allowance m M (r s) := by
  apply two_rates (h.pulse s t) (fun u _ => h.inside u) hD
  rwa [intervalIntegral.integral_same, sub_zero]

end Trajectory
end Nonlinear.Layer
