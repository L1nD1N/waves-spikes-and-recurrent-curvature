module

public import Nonlinear.LayerLaw
public import Nonlinear.LayerPhase
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Existence, uniqueness and reflection for the scalar twist orbit.
The phase is inverted on its entire open interval by the intermediate
value theorem, then differentiated using the derivative of the inverse. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer
open Real Set Filter
open scoped Topology

def time (m M r : ℝ) :=
  (log (r-m) - (m/M) * log (M-r) - (1-m/M) * log r) / (2-m^2/2)

theorem Point.time_phase (p : Point) :
    time p.m p.M p.R = p.phase / p.q := rfl

/-- Centering is fixed by the exact phase, not by a free time shift. -/
structure Trajectory (m M : ℝ) (r : ℝ → ℝ) : Prop where
  pair : Pair m M
  inside : ∀ t, r t ∈ Ioo m M
  phase : ∀ t, time m M (r t) = t

namespace Pair
variable {m M : ℝ} (h : Pair m M)
include h

theorem q_pos : 0 < 2 - m^2/2 := by nlinarith [h.pos, h.low]

theorem time_rate {r : ℝ} (hr : r ∈ Ioo m M) :
    HasDerivAt (time m M) ((r * (r - m) * (M - r) / 2)⁻¹) r := by
  have hm := h.pos.trans hr.1
  have hM : 0 < M := by linarith [h.high]
  have hl := sub_pos.mpr hr.1
  have hu := sub_pos.mpr hr.2
  have d := hasDerivAt_id' r
  apply ((((d.sub_const m).log hl.ne').fun_sub
    (((d.const_sub M).log hu.ne').const_mul (m/M))).fun_sub
      ((d.log hm.ne').const_mul (1-m/M)) |>.div_const _).congr_deriv
  rw [div_eq_iff h.q_pos.ne']
  field_simp
  linear_combination M * h.product

theorem time_increasing : StrictMonoOn (time m M) (Ioo m M) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun _ hr => (h.time_rate hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  have hu := interior_subset hr
  rw [(h.time_rate hu).deriv]
  exact inv_pos.mpr (div_pos (mul_pos (mul_pos (h.pos.trans hu.1) (sub_pos.mpr hu.1))
    (sub_pos.mpr hu.2)) (by norm_num))

theorem time_onto (t : ℝ) : ∃ r ∈ Ioo m M, time m M r = t := by
  let c := exp (t * (2-m^2/2))
  let F := fun r : ℝ => r-m - c * (M-r)^(m/M) * r^(1-m/M)
  have hM : 0 < M := by linarith [h.high]
  have hn := div_pos h.pos hM
  have hn' := sub_pos.mpr ((div_lt_one hM).mpr (sub_pos.mp h.gap))
  have hc : Continuous F :=
    (continuous_id.sub continuous_const).sub
      ((continuous_const.mul
        ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr hn.le))).mul
          (continuous_id.rpow_const (fun _ => Or.inr hn'.le)))
  have hl : F m < 0 := by
    dsimp only [F]
    rw [sub_self]
    exact sub_neg.mpr (mul_pos (mul_pos (exp_pos _) (rpow_pos_of_pos h.gap _))
      (rpow_pos_of_pos h.pos _))
  have hu : 0 < F M := by
    dsimp only [F]
    rw [sub_self, Real.zero_rpow hn.ne', mul_zero, zero_mul, sub_zero]
    exact h.gap
  obtain ⟨r, hr, he⟩ := intermediate_value_Ioo (sub_pos.mp h.gap).le hc.continuousOn ⟨hl,hu⟩
  refine ⟨r, hr, ?_⟩
  have hr' := h.pos.trans hr.1
  have hu' := sub_pos.mpr hr.2
  have he' : r-m = c * (M-r)^(m/M) * r^(1-m/M) := sub_eq_zero.mp he
  rw [time, he', Real.rpow_def_of_pos hu', Real.rpow_def_of_pos hr']
  dsimp only [c]
  rw [← exp_add, ← exp_add, log_exp, div_eq_iff h.q_pos.ne']
  ring

theorem trajectory : ∃! r, Trajectory m M r := by
  choose r hi hp using h.time_onto
  refine ⟨r, ⟨h,hi,hp⟩, ?_⟩
  intro f hf
  funext t
  exact h.time_increasing.injOn (hf.inside t) (hi t) ((hf.phase t).trans (hp t).symm)

end Pair

namespace Trajectory
variable {m M : ℝ} {r : ℝ → ℝ} (h : Trajectory m M r)
include h

theorem inverse {z : ℝ} (hz : z ∈ Ioo m M) : r (time m M z) = z :=
  h.pair.time_increasing.injOn (h.inside _) hz (h.phase _)

theorem increasing : StrictMono r := by
  intro u v huv
  apply (h.pair.time_increasing.lt_iff_lt (h.inside u) (h.inside v)).mp
  rwa [h.phase, h.phase]

theorem continuous : Continuous r := by
  apply continuous_iff_continuousAt.mpr
  intro t
  refine (h.increasing.strictMonoOn (s := univ)).continuousAt_of_image_mem_nhds
    univ_mem (mem_of_superset (isOpen_Ioo.mem_nhds (h.inside t)) ?_)
  intro z hz
  exact ⟨time m M z, mem_univ _, h.inverse hz⟩

theorem radial (t : ℝ) :
    HasDerivAt r (r t * (r t - m) * (M - r t) / 2) t := by
  have ht := h.inside t
  have hp := mul_pos (mul_pos (h.pair.pos.trans ht.1) (sub_pos.mpr ht.1)) (sub_pos.mpr ht.2)
  have he := HasDerivAt.of_local_left_inverse (h.continuous.continuousAt (x := t))
    (h.pair.time_rate ht) (inv_ne_zero (div_pos hp (by norm_num : (0 : ℝ) < 2)).ne')
    (Eventually.of_forall h.phase)
  rwa [inv_inv] at he

theorem incoming : Tendsto r atBot (𝓝 m) := by
  refine tendsto_order.mpr ⟨fun z hz => Eventually.of_forall fun t => hz.trans (h.inside t).1,
    fun z hz => ?_⟩
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hz (sub_pos.mp h.pair.gap))
  filter_upwards [eventually_lt_atBot (time m M y)] with t ht
  have ht' := h.increasing ht
  rw [h.inverse ⟨hy, (lt_min_iff.mp hy').2⟩] at ht'
  exact ht'.trans (lt_min_iff.mp hy').1

theorem outgoing : Tendsto r atTop (𝓝 M) := by
  refine tendsto_order.mpr ⟨fun z hz => ?_,
    fun z hz => Eventually.of_forall fun t => (h.inside t).2.trans hz⟩
  obtain ⟨y,hy,hy'⟩ := exists_between (max_lt hz (sub_pos.mp h.pair.gap))
  filter_upwards [eventually_gt_atTop (time m M y)] with t ht
  have ht' := h.increasing ht
  rw [h.inverse ⟨(max_lt_iff.mp hy).2, hy'⟩] at ht'
  exact (max_lt_iff.mp hy).1.trans ht'

theorem reflection : Tendsto r atBot (𝓝 m) ∧ Tendsto r atTop (𝓝 (4/m)) := by
  rw [← h.pair.reflected]
  exact ⟨h.incoming, h.outgoing⟩

theorem center : r (time m M 1) = 1 :=
  h.inverse ⟨h.pair.low, by linarith [h.pair.high]⟩

omit h in
theorem upper_bound (t : ℝ) : (r t - m) * (M - r t) ≤ (M-m)^2 / 4 := by
  nlinarith [sq_nonneg (r t - (m+M)/2)]

theorem peak :
    ∃! t, (r t - m) * (M - r t) = (M-m)^2 / 4 := by
  have z : (m+M)/2 ∈ Ioo m M := ⟨by linarith [h.pair.gap], by linarith [h.pair.gap]⟩
  refine ⟨time m M ((m+M)/2), ?_, ?_⟩
  · dsimp only
    rw [h.inverse z]
    ring
  · intro t ht
    apply h.increasing.injective
    rw [h.inverse z]
    apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    linear_combination -ht

end Trajectory
end Nonlinear.Layer
