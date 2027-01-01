module
public import Bianchi32.CutTest

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric Lane
open scoped Topology

/-! Continuity of arrival in the exact flow. Only fixed-time continuity of
the original solution map and compactness of the constraint surface are used. -/

theorem jointly_continuous : Continuous (fun z : Vec × ℝ => orbit z.1 z.2) := by
  obtain ⟨C,hC⟩ := space_compact.exists_bound_of_continuousOn field_smooth.continuous.continuousOn
  have hp : 0 < |C|+1 := by positivity
  have hu : ∀ (y : Vec) (s t : ℝ), dist (orbit y s) (orbit y t) ≤ (|C|+1)*dist s t := by
    intro y s t
    rw [dist_eq_norm,dist_eq_norm]
    exact (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := orbit y) (f' := fun a => field (orbit y a))
      (fun a _ => ((orbit_path y).ode a).hasDerivWithinAt)
      (fun a _ => by linarith [hC _ ((orbit_path y).stays a), le_abs_self C])
      (mem_univ t) (mem_univ s)
  rw [Metric.continuous_iff]
  rintro ⟨x,t⟩ ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuous_iff.mp (continuous_orbit t) x (ε/2) (by positivity)
  refine ⟨min δ ((ε/2)/(|C|+1)), by positivity, ?_⟩
  rintro ⟨y,s⟩ h
  rw [Prod.dist_eq] at h
  have hx : dist y x < δ := (max_lt_iff.mp (lt_min_iff.mp h).1).1
  have ht : dist s t < (ε/2)/(|C|+1) := (max_lt_iff.mp (lt_min_iff.mp h).2).2
  have ht' := (lt_div_iff₀ hp).mp ht
  change dist (orbit y s) (orbit x t) < ε
  have hy : dist (orbit y t) (orbit x t) < ε/2 := hh y hx
  linarith only [hu y s t, dist_triangle (orbit y s) (orbit y t) (orbit x t), ht', hy]

abbrev Incoming := {d : Data // start (orbit d.val 0)}
def run (d : Incoming) := orbit d.val.val
theorem run_path (d : Incoming) : Path (run d) := orbit_path _
theorem run_entry (d : Incoming) : start (run d 0) := d.property
theorem run_a (d : Incoming) : ∀ t, 0 < run d t 5 := a_pos (orbit_path _) (orbit_pos _)
theorem run_r (d : Incoming) (t : ℝ) : 0 < run d t 2 := by
  apply (run_path d).positive 2 K ck (fun q => rfl) _ t
  rw [run,orbit_zero]
  exact mul_pos (weight_pos _) d.val.property

def cutTime (d : Incoming) : ℝ :=
  Classical.choose (cut_exists (run_path d) (run_a d) (run_r d) (run_entry d))

theorem time_spec (d : Incoming) : CutAt (run d) (cutTime d) :=
  Classical.choose_spec (cut_exists (run_path d) (run_a d) (run_r d) (run_entry d))

theorem run_cont : Continuous (fun z : Incoming × ℝ => run z.1 z.2) :=
  by
    have H : Continuous (fun z : Incoming × ℝ => (z.1.val.val,z.2)) := by fun_prop
    simpa only [run,Function.comp_def] using jointly_continuous.comp H

theorem run_logs :
    Continuous (fun z : Incoming × ℝ => mm (run z.1 z.2)) ∧
    Continuous (fun z : Incoming × ℝ => vv (run z.1 z.2)) := by
  have h2 := (continuous_apply (2 : Fin 6)).comp run_cont
  have h5 := (continuous_apply (5 : Fin 6)).comp run_cont
  have hB := (show Continuous Bsq by unfold Bsq; fun_prop).comp run_cont
  exact ⟨(h2.log (fun z => (run_r z.1 z.2).ne')).neg,
    (h5.log (fun z => (run_a z.1 z.2).ne')).neg.sub
      ((hB.log (fun z => (Bsq_pos (run_a z.1 z.2)).ne')).neg.div_const 2)⟩

theorem level_cont : Continuous (fun z : Incoming × ℝ => level (run z.1 z.2)) :=
  (run_logs.1.min run_logs.2).sub continuous_const

set_option maxHeartbeats 600000 in
theorem cutTime_cont : Continuous cutTime := by
  rw [continuous_iff_continuousAt]
  intro d
  change Tendsto cutTime (𝓝 d) (𝓝 (cutTime d))
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hu := isOpen_lt (continuous_const (y := (0:ℝ))) level_cont
    have hsub : {d} ×ˢ Icc (0:ℝ) a ⊆
        {z : Incoming × ℝ | 0 < level (run z.1 z.2)} := by
      rintro ⟨x,t⟩ ⟨h,h'⟩
      change x = d at h
      subst x
      exact (time_spec d).2.2 t ⟨h'.1,h'.2.trans_lt ha⟩
    obtain ⟨U,V,ho,_,hd,hv,hh⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hu hsub
    filter_upwards [ho.mem_nhds (hd (mem_singleton d))] with x hx
    by_contra! h
    have sub : cutTime x ∈ Icc 0 a := ⟨(time_spec x).1.le,h⟩
    have hu' : (x, cutTime x) ∈ U ×ˢ V := ⟨hx,hv sub⟩
    have hp := hh hu'
    change 0 < level (run x (cutTime x)) at hp
    exact hp.ne' (time_spec x).2.1
  · intro a ha
    have hg := cut_crossing (run_path d) (run_a d) (run_r d) (run_entry d) (time_spec d)
    obtain ⟨s,hs,hs1,hs2⟩ := (hg.and
      (show ∀ᶠ s in 𝓝[>] cutTime d, s ∈ Ioo (cutTime d) a from Ioo_mem_nhdsGT ha)).exists
    have hf : Continuous (fun x : Incoming => level (run x s)) := by
      have H : Continuous (fun x : Incoming => (x,s)) := by fun_prop
      simpa only [Function.comp_def] using level_cont.comp H
    filter_upwards [(isOpen_lt hf continuous_const).mem_nhds hs] with x hx
    change level (run x s) < 0 at hx
    by_contra! h
    exact hx.not_ge ((time_spec x).2.2 s ⟨((time_spec d).1.trans hs1).le,hs2.trans_le h⟩).le

def cutDiff (d : Incoming) := mm (run d (cutTime d)) - vv (run d (cutTime d))

theorem cutDiff_cont : Continuous cutDiff :=
  by
    have H : Continuous (fun x : Incoming => (x,cutTime x)) := continuous_id.prodMk cutTime_cont
    unfold cutDiff
    simpa only [Pi.sub_apply,Function.comp_def] using (run_logs.1.sub run_logs.2).comp H

end Bianchi32

