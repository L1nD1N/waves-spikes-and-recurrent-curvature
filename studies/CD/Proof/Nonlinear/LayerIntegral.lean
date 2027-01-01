module

public import Nonlinear.LayerPhase
public import Nonlinear.LayerLift
public import Nonlinear.LayerProjection
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Integrated forms for the three modulation parameters and for the
two scalar projections of the actual solution. Only interval integrability
of the displayed sources is used in addition to the pointwise equations. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer
open Real Set MeasureTheory

def seedError (p : ℝ → Point) (Γ a d : ℝ → ℝ) (u : ℝ) :=
  (p u).angular / 2 * (exp (-Γ u) + exp (Γ u) * seed a d u ^ 2)

/-- Lower and upper expressions for the very same drift. -/
def clockError (upper : Bool) (p : ℝ → Point) (u : ℝ) :=
  (if upper then (p u).lateError else (p u).earlyError) + (p u).m * (p u).dm * u

/-- All three parameters at one event, with a choice of regular formula
for the radial clock. This choice need not be continuous in time. -/
theorem modulation {p : ℝ → Point} {Γ a d : ℝ → ℝ} {u : ℝ}
    (j : Jet p u) (l : Column p Γ a d u) (h : (p u).Interior) (ha : a u ≠ 0)
    (ε : ℝ) (upper : Bool) :
    HasDerivAt (fun v => (p v).m) (p u).dm u ∧
    HasDerivAt (fun v => (p v).clock ε v) (clockError upper p u) u ∧
    HasDerivAt (seed a d) (seedError p Γ a d u) u := by
  refine ⟨j.lower_root h, ?_, l.seed_rate ha⟩
  cases upper
  · exact j.clock_early h ε
  · exact j.clock_late h ε

theorem modulation_integral {p : ℝ → Point} {Γ a d : ℝ → ℝ} {s t : ℝ}
    (j : ∀ u ∈ uIcc s t, Jet p u)
    (l : ∀ u ∈ uIcc s t, Column p Γ a d u)
    (h : ∀ u ∈ uIcc s t, (p u).Interior) (ha : ∀ u ∈ uIcc s t, a u ≠ 0)
    (ε : ℝ) (upper : ℝ → Bool)
    (im : IntervalIntegrable (fun u => (p u).dm) volume s t)
    (ib : IntervalIntegrable (fun u => clockError (upper u) p u) volume s t)
    (ig : IntervalIntegrable (seedError p Γ a d) volume s t) :
    (p t).m - (p s).m = (∫ u in s..t, (p u).dm) ∧
    (p t).clock ε t - (p s).clock ε s = (∫ u in s..t, clockError (upper u) p u) ∧
    seed a d t - seed a d s = (∫ u in s..t, seedError p Γ a d u) := by
  have der (u : ℝ) (hu : u ∈ uIcc s t) :=
    modulation (j u hu) (l u hu) (h u hu) (ha u hu) ε (upper u)
  exact ⟨(intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => (der u hu).1) im).symm,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => (der u hu).2.1) ib).symm,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => (der u hu).2.2) ig).symm⟩

theorem speed_integral {p : ℝ → Point} {s t : ℝ} (j : ∀ u ∈ uIcc s t, Jet p u)
    (h : ∀ u ∈ uIcc s t, 0 < (p u).R) (hc : ∀ u ∈ uIcc s t, 0 < (p u).c)
    (hi : IntervalIntegrable (fun u => -(p u).radial / (p u).R) volume s t) :
    (p t).c * exp t / (p t).R =
      (p s).c * exp s / (p s).R * exp (∫ u in s..t, -(p u).radial / (p u).R) := by
  have he (u : ℝ) (hu : u ∈ uIcc s t) :
      (p u).c * exp u / (p u).R = exp (log (p u).c + u - log (p u).R) := by
    rw [exp_sub, exp_add, exp_log (hc u hu), exp_log (h u hu)]
  rw [he t right_mem_uIcc, he s left_mem_uIcc, ← exp_add,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu => (j u hu).speed_ratio (h u hu) (hc u hu)) hi, add_sub_cancel]

def projectedError (p : ℝ → Point) (Γ : ℝ → ℝ) (q dq : Point → ℝ) (s u : ℝ) :=
  source (q (p u)) (dq (p u)) (p u).R (p u).radial (Γ u - Γ s) (u - s)

def weight (p : ℝ → Point) (Γ : ℝ → ℝ) (q dq : Point → ℝ) (s t : ℝ) :=
  exp ((2 - q (p t)/2) * (Γ t - Γ s)) *
    (q (p s) / (p s).R - 1 + ∫ u in s..t, projectedError p Γ q dq s u)

private theorem projected_integral {p : ℝ → Point} {Γ : ℝ → ℝ} {q dq : Point → ℝ} {s t : ℝ}
    (der : ∀ u ∈ uIcc s t, HasDerivAt
      (projection (fun v => q (p v)) (fun v => (p v).R) Γ s) (projectedError p Γ q dq s u) u)
    (hi : IntervalIntegrable (projectedError p Γ q dq s) volume s t) :
    exp (2 * ((Γ t - Γ s) - (t - s))) * (q (p t) / (p t).R - 1) =
      weight p Γ q dq s t := by
  rw [weight, intervalIntegral.integral_eq_sub_of_hasDerivAt der hi]
  simp only [projection, sub_self, mul_zero, zero_div, exp_zero, one_mul]
  rw [add_sub_cancel, ← mul_assoc, ← exp_add]
  congr 2
  ring

/-- Exact perturbed scalar law. Both roots and the radial error can vary.
The left side is a scalar model factor along the actual primitive Γ.
No assertion about the spacetime curvature gradient is an input or a
conclusion of this identity. -/
theorem perturbed_law {p : ℝ → Point} {Γ : ℝ → ℝ} {s t : ℝ}
    (j : ∀ u ∈ uIcc s t, Jet p u)
    (h : ∀ u ∈ uIcc s t, (p u).Interior)
    (dΓ : ∀ u ∈ uIcc s t, HasDerivAt Γ (p u).R u)
    (im : IntervalIntegrable (projectedError p Γ Point.m Point.dm s) volume s t)
    (iM : IntervalIntegrable (projectedError p Γ Point.M Point.dM s) volume s t) :
    exp (2 * ((Γ t - Γ s) - (t - s))) =
      ((p t).m * weight p Γ Point.M Point.dM s t -
       (p t).M * weight p Γ Point.m Point.dm s t) / (p t).gap := by
  have hm := projected_integral (fun u hu => (j u hu).projection_lower (h u hu) (dΓ u hu) s) im
  have hM := projected_integral (fun u hu => (j u hu).projection_upper (h u hu) (dΓ u hu) s) iM
  apply (eq_div_iff (h t right_mem_uIcc).gap_pos.ne').mpr
  rw [← Point.sub_roots]
  linear_combination (p t).m * hM - (p t).M * hm

end Nonlinear.Layer
