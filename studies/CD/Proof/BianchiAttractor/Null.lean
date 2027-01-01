module
public import BianchiAttractor.Expansion

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

/-- No compact forward invariant set of positive divergence carries volume.
All small steps are taken in one bounded convex neighborhood. -/
theorem null_of_expansion {F : Vec → Vec} {S : Set Vec} {c : ℝ}
    (hF : ContDiff ℝ 1 F) (hS : IsCompact S) (hf : forward F S)
    (hc : 0 < c) (hdiv : ∀ x ∈ S, c < divergence F x) : volume S = 0 := by
  obtain ⟨r,hr,hdet⟩ := uniform_det hS hF hdiv
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall (0 : Vec)
  let U := closedBall (0 : Vec) (R+r)
  have hu : IsCompact U := isCompact_closedBall _ _
  have hn : ∀ x ∈ S, ∀ y, dist y x < r → y ∈ U := by
    intro x hx y hy
    have hh := Metric.mem_closedBall.mp (hR hx)
    exact Metric.mem_closedBall.mpr (by linarith [dist_triangle y x (0:Vec)])
  obtain ⟨k,hk⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall _ _) hu
  obtain ⟨B,hB⟩ := hS.exists_bound_of_continuousOn hF.continuous.continuousOn
  have hb (x : Vec) (hx : x ∈ S) : ‖F x‖ ≤ |B| := (hB x hx).trans (le_abs_self _)
  rw [← measureReal_eq_zero_iff hS.measure_lt_top.ne]
  by_contra he
  have hpos : 0 < volume.real S := lt_of_le_of_ne measureReal_nonneg (Ne.symm he)
  obtain ⟨T,ht⟩ := exists_gt (max (0:ℝ) (volume.real U/(c*volume.real S)))
  have ht' := (le_max_left _ _).trans_lt ht
  have hlt := (div_lt_iff₀ (mul_pos hc hpos)).mp ((le_max_right _ _).trans_lt ht)
  have hi := finite_expansion hF hS hu hf hk hb (abs_nonneg _) hc hr hn hdet ht'
  linarith only [hi,hlt,hpos]

end BianchiAttractor

