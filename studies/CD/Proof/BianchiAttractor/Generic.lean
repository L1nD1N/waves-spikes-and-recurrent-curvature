module
public import BianchiAttractor.Escape

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The exact basin is a dense Gδ of full Lebesgue measure in the
smooth ratio coordinates. No assertion of an open basin is made. -/

open MeasureTheory

def basin : Set Vec :=
  {y | Tendsto (fun t => orbit y t 5) atTop (𝓝 0)}

def floorSet (j : ℕ) := trapped (1/((j:ℝ)+1))

theorem exact_basin : basin = (⋃ j, floorSet j)ᶜ := by
  ext y
  constructor
  · intro h hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    have hh : Tendsto (fun t => orbit y t 5) atTop (𝓝 0) := h
    obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (hh.eventually (gt_mem_nhds (by positivity : 0 < 1/((j:ℝ)+1))))).exists
    exact (hj t ht).not_gt hu
  · intro h
    apply decay (orbit_path y) (orbit_pos y)
    intro ε he
    obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
    by_contra! hh
    exact h (mem_iUnion.mpr ⟨j,fun t ht => hj.le.trans (hh t ht)⟩)

theorem compact_floor (j : ℕ) : IsCompact (floorSet j) := by
  have he : spread 0 = id := by
    funext y i
    fin_cases i <;> simp [spread]
  simpa only [he,preimage_id,floorSet] using
    compact_upstairs 0 (show (0:ℝ) < 1/((j:ℝ)+1) by positivity)

theorem floor_null (j : ℕ) : volume (floorSet j) = 0 :=
  trapped_null (by positivity)

theorem basin_full : volume basinᶜ = 0 := by
  rw [exact_basin,compl_compl]
  exact measure_iUnion_null floor_null

theorem basin_gdelta : IsGδ basin := by
  rw [exact_basin,compl_iUnion]
  exact IsGδ.iInter (fun j => (compact_floor j).isClosed.isOpen_compl.isGδ)

theorem basin_dense : Dense basin := by
  rw [dense_iff_closure_eq]
  simpa [interior_compl] using Measure.interior_eq_empty_of_null basin_full

theorem basin_residual : basin ∈ residual Vec :=
  mem_residual.mpr ⟨basin,Subset.rfl,basin_gdelta,basin_dense⟩

theorem basin_meagre_compl : IsMeagre basinᶜ := by
  rw [exact_basin,compl_compl]
  exact isMeagre_iUnion fun j =>
    ((compact_floor j).isClosed.isNowhereDense_iff.mpr
      (Measure.interior_eq_empty_of_null (floor_null j))).isMeagre

lemma ratio_shift (y : Vec) (s t : ℝ) :
    orbit (ratios (orbit y s)) t = orbit y (s+t) := by
  have he : orbit (ratios (orbit y s)) = fun u => orbit y (s+u) := by
    apply (orbit_path _).ode.unique ((orbit_path y).shift s).ode (t := 0)
    rw [orbit_zero,add_zero,stateOf_ratios ((orbit_path y).stays s)
      (a_pos (orbit_path y) (orbit_pos y) s)]
  exact congrFun he t

theorem basin_invariant (y : Vec) (s : ℝ) :
    ratios (orbit y s) ∈ basin ↔ y ∈ basin := by
  change Tendsto _ _ _ ↔ Tendsto _ _ _
  constructor
  · intro h
    have hh := h.comp (tendsto_atTop_add_const_left _ (-s) tendsto_id)
    simpa [Function.comp_def,ratio_shift] using hh
  · intro h
    have hh := h.comp (tendsto_atTop_add_const_left _ s tendsto_id)
    simpa [Function.comp_def,ratio_shift] using hh

end BianchiAttractor

