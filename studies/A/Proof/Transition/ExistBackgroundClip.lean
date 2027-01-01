module
public import Transition.Centered
public import Mathlib.Analysis.ODE.ExistUnique

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

open Tilt

/-! Clip the vector field coordinatewise to the compact comparison box.
Projection onto each interval is nonexpanding. In the product sup norm
this keeps the original Lipschitz bound and ensures that the extension
is globally bounded. -/

private def clip (r x : ℝ) : ℝ := max (-r) (min r x)

private theorem clip_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |clip r x| ≤ r :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_left ..)⟩

private theorem clip_eq {r x : ℝ} (hx : |x| ≤ r) : clip r x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  rw [clip,min_eq_right hu,max_eq_right hl]

private theorem clip_dist (r x y : ℝ) : dist (clip r x) (clip r y) ≤ dist x y := by
  have hc : LipschitzWith 1 (clip r) := (LipschitzWith.id.const_min r).const_max (-r)
  simpa using hc.dist_le_mul x y

private def clamp (M : ℝ) (x : Point) : Point :=
  (fun i => clip (M+1) (x.1 i), clip (1/2) x.2.1, clip 1 x.2.2.1, clip 2 x.2.2.2)

private theorem clamp_mem {M : ℝ} (hM : 0 ≤ M) (x : Point) :
    clamp M x ∈ box M := by
  rw [box_mem]
  refine ⟨?_,clip_le (by norm_num) _,clip_le (by norm_num) _,clip_le (by norm_num) _⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun i => clip_le (by positivity) _

private theorem clamp_eq {M : ℝ} {x : Point} (hx : x ∈ box M) :
    clamp M x = x := by
  obtain ⟨hu,he,hn,hd⟩ := box_mem.mp hx
  have hv (i : Fin 4) : |x.1 i| ≤ M+1 := (norm_le_pi_norm x.1 i).trans hu
  simp only [clamp,clip_eq he,clip_eq hn,clip_eq hd,clip_eq (hv _)]

private theorem clamp_dist (M : ℝ) (x y : Point) :
    dist (clamp M x) (clamp M y) ≤ dist x y := by
  simp only [clamp,Prod.dist_eq]
  refine max_le_max ?_ (max_le_max (clip_dist ..) (max_le_max (clip_dist ..) (clip_dist ..)))
  apply (dist_pi_le_iff dist_nonneg).mpr
  exact fun i => (clip_dist ..).trans (dist_le_pi_dist x.1 y.1 i)

private theorem clipped_lipschitz {M : ℝ} (hM : 0 ≤ M) :
    LipschitzWith (K M) (field ∘ clamp M) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact ((K_spec M).dist_le_mul _ (clamp_mem hM x) _ (clamp_mem hM y)).trans
    (mul_le_mul_of_nonneg_left (clamp_dist M x y) (K M).coe_nonneg)

private theorem clipped_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ≥0, ∀ x : Point, ‖field (clamp M x)‖ ≤ B := by
  have hc : IsCompact (box M) :=
    (isCompact_closedBall ..).prod ((isCompact_closedBall ..).prod
      ((isCompact_closedBall ..).prod (isCompact_closedBall ..)))
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (K_spec M).continuousOn
  exact ⟨⟨|C|,abs_nonneg _⟩,fun x => (hC _ (clamp_mem hM x)).trans (le_abs_self C)⟩

/-- The extension is bounded on all of Point. A single Picard theorem
therefore gives a curve on the entire finite time interval. -/
private theorem clipped_solution {M b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (p : Point) :
    ∃ x : ℝ → Point, x 0 = p ∧ ContinuousOn x (Icc (-b) b) ∧
      ∀ t ∈ Ioo (-b) b, HasDerivAt x (field (clamp M (x t))) t := by
  obtain ⟨B,hB⟩ := clipped_bound hM
  let t₀ : Icc (-b) b := ⟨0,neg_nonpos.mpr hb,hb⟩
  let r : ℝ≥0 := ⟨B*b,by positivity⟩
  have hp : IsPicardLindelof (fun _ x => field (clamp M x)) t₀ p r 0 B (K M) := by
    refine ⟨fun _ _ => (clipped_lipschitz hM).lipschitzOnWith,fun _ _ => continuousOn_const,
      fun _ _ x _ => hB x,?_⟩
    change (B : ℝ) * max (b-0) (0- -b) ≤ (B : ℝ)*b - (0 : ℝ≥0)
    simp
  obtain ⟨x,hx,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨x,hx,fun t ht => (hd t ht).continuousWithinAt,fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A sufficiently close central point gives an actual solution of the
unmodified normalized background equations on both sides of zero. -/
theorem exists_centered {M m b ε : ℝ} (hm : |m| ≤ M) (hb : 0 ≤ b)
    {p : Point} (hi : dist p (model m 1 0) ≤ ε) (hsmall : ε * exp (K M * b) < 1/2) :
    ∃ x : ℝ → Point, x 0 = p ∧ ContinuousOn x (Icc (-b) b) ∧
      (∀ t ∈ Ioo (-b) b, HasDerivAt x (field (x t)) t) ∧
      ∀ t ∈ Icc (-b) b, dist (x t) (model m 1 t) < 1/2 := by
  obtain ⟨x,hx,hc,hd⟩ := clipped_solution ((abs_nonneg _).trans hm) hb p
  have hs (t : ℝ) : ball (model m 1 t) (1/2) ⊆ box M :=
    tube_subset ((taub_norm m t).trans hm) (by norm_num)

  have heq (t : ℝ) (ht : t ∈ Ioo (-b) b) (hnear : dist (x t) (model m 1 t) < 1/2) :
      HasDerivAt x (field (x t)) t := by
    have h := hd t ht
    rwa [clamp_eq (hs t (show x t ∈ ball (model m 1 t) (1/2) from hnear))] at h
  have hh (t : ℝ) (ht : t ∈ Icc (-b) b) : dist (x t) (model m 1 t) < 1/2 := by
    have hy : Continuous (model m 1) :=
      continuous_iff_continuousAt.mpr fun t => (model_deriv m 1 t).continuousAt
    have he := dist_nonneg.trans hi
    have ht' := abs_le.mpr ht
    refine lt_of_le_of_lt (centered_tube (K_spec M) hc heq hy.continuousOn
      (fun t _ => model_deriv m 1 t) (fun t _ => hs t) (by rwa [hx]) hsmall t ht) ?_
    exact lt_of_le_of_lt (by gcongr) hsmall
  exact ⟨x,hx,hc,fun t ht => heq t ht (hh t (Ioo_subset_Icc_self ht)),hh⟩

end Transition.Background
