module

public import Nonlinear.LayerRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Regular formulas for the drift of the twist clock on both halves of
a pulse. The lower formula avoids division by R − m, and the upper
formula avoids division by M − R. Both retain all spatial errors. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

open Real Filter
open scoped Topology

namespace Point
variable (p : Point)

def q := 2 - p.m^2 / 2
def phase := log (p.R - p.m) - p.ratio * log (p.M - p.R) -
    (1 - p.ratio) * log p.R
def clock (ε t : ℝ) := p.phase - log ε - p.q * t

def before := log p.N - (1 + p.ratio) * log (p.M - p.R) -
    (1 - p.ratio) * log p.R
def after := -p.ratio * log p.N + (1 + p.ratio) * log (p.R - p.m) -
    (1 - p.ratio) * log p.R

def earlyError :=
  -p.loss - p.dRatio * log (p.M - p.R) -
    (1 + p.ratio) * ((p.dM - p.radial) / (p.M - p.R)) +
    p.dRatio * log p.R - (1 - p.ratio) * (p.radial / p.R)

def lateError :=
  p.ratio * p.loss - p.dRatio * log p.N + p.dRatio * log (p.R - p.m) +
    (1 + p.ratio) * ((p.radial - p.dm) / (p.R - p.m)) +
    p.dRatio * log p.R - (1 - p.ratio) * (p.radial / p.R)

namespace Interior
variable {p} (h : p.Interior)
include h

theorem phase_before : p.phase = p.before := by
  rw [Point.phase, Point.before, h.factor, log_mul (sub_pos.mpr h.lower).ne'
    (sub_pos.mpr h.upper).ne']
  ring

theorem phase_after : p.phase = p.after := by
  rw [Point.phase, Point.after, h.factor, log_mul (sub_pos.mpr h.lower).ne'
    (sub_pos.mpr h.upper).ne']
  ring

private theorem early_main :
    (2 - p.R^2 / 2 + p.N / 2) +
      (1 + p.ratio) * ((p.N * p.R / 2) / (p.M - p.R)) -
      (1 - p.ratio) * (p.N / 2) = p.q := by
  have hM := h.M_pos
  have hr := sub_pos.mpr h.upper
  rw [Point.ratio, Point.q, h.factor]
  field_simp
  ring

private theorem late_main :
    -p.ratio * (2 - p.R^2 / 2 + p.N / 2) +
      (1 + p.ratio) * ((p.N * p.R / 2) / (p.R - p.m)) -
      (1 - p.ratio) * (p.N / 2) = p.q := by
  have hM := h.M_pos
  have hr := sub_pos.mpr h.lower
  rw [Point.ratio, Point.q, h.factor]
  field_simp
  linear_combination (p.M + p.m) * h.product

end Interior
end Point

namespace Jet

variable {p : ℝ → Point} {t : ℝ} (j : Jet p t) (h : (p t).Interior)
include j h

theorem nearby : ∀ᶠ s in 𝓝 t, (p s).Interior := by
  filter_upwards [((j.radius h.radius).continuousAt.eventually (lt_mem_nhds h.radius)),
    (j.n.continuousAt.eventually (lt_mem_nhds h.twist))] with s hR hN
  exact ⟨hR,hN⟩

theorem phase_early :
    HasDerivAt (fun s => (p s).phase) ((p t).q + (p t).earlyError) t := by
  have dr := j.radius h.radius
  have dν := j.root_ratio h
  have d := ((j.log_twist h.twist).fun_sub ((dν.const_add 1).fun_mul
    (((j.upper_root h).fun_sub dr).log (sub_pos.mpr h.upper).ne'))).fun_sub
      ((dν.const_sub 1).fun_mul (dr.log h.radius.ne'))
  have de : HasDerivAt (fun s => (p s).before) ((p t).q + (p t).earlyError) t := by
    apply d.congr_deriv
    have hc : ((p t).N * (p t).R / 2) / (p t).R = (p t).N / 2 := by
      have hr := h.radius
      field_simp
    rw [Point.earlyError, ← h.early_main, add_div _ (p t).radial, hc]
    simp only [sub_div, add_div]
    ring
  exact de.congr_of_eventuallyEq ((j.nearby h).mono fun _ hs => hs.phase_before)

theorem phase_late :
    HasDerivAt (fun s => (p s).phase) ((p t).q + (p t).lateError) t := by
  have dr := j.radius h.radius
  have dν := j.root_ratio h
  have d := ((dν.neg.fun_mul (j.log_twist h.twist)).fun_add ((dν.const_add 1).fun_mul
    ((dr.fun_sub (j.lower_root h)).log (sub_pos.mpr h.lower).ne'))).fun_sub
      ((dν.const_sub 1).fun_mul (dr.log h.radius.ne'))
  have de : HasDerivAt (fun s => (p s).after) ((p t).q + (p t).lateError) t := by
    apply d.congr_deriv
    have hc : ((p t).N * (p t).R / 2) / (p t).R = (p t).N / 2 := by
      have hr := h.radius
      field_simp
    rw [Point.lateError, ← h.late_main]
    simp only [Pi.neg_apply, sub_div, add_div, hc]
    ring
  exact de.congr_of_eventuallyEq ((j.nearby h).mono fun _ hs => hs.phase_after)

theorem q_deriv :
    HasDerivAt (fun s => (p s).q) (-(p t).m * (p t).dm) t := by
  apply ((((j.lower_root h).pow 2).div_const 2).const_sub 2).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem clock_early (ε : ℝ) :
    HasDerivAt (fun s => (p s).clock ε s)
      ((p t).earlyError + (p t).m * (p t).dm * t) t := by
  apply (((j.phase_early h).sub_const (log ε)).fun_sub
    ((j.q_deriv h).fun_mul (hasDerivAt_id' t))).congr_deriv
  ring

theorem clock_late (ε : ℝ) :
    HasDerivAt (fun s => (p s).clock ε s)
      ((p t).lateError + (p t).m * (p t).dm * t) t := by
  apply (((j.phase_late h).sub_const (log ε)).fun_sub
    ((j.q_deriv h).fun_mul (hasDerivAt_id' t))).congr_deriv
  ring

end Jet
end Nonlinear.Layer
