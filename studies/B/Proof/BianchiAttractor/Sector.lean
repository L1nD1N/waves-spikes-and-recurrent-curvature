module
public import BianchiAttractor.Formulation

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric MeasureTheory
open scoped Topology

/-! The sign convention (13) with A > 0. Category is relative to the
chosen half-space. The restricted measure is four-dimensional even on
the closed half-space, so no intrinsic assertion on R₁ = 0 is implied. -/

def positiveData : Set Vec := {y | 0 < y 3}
def luData : Set Vec := {y | 0 ≤ y 3}
def luFace : Set State := (typeI ∪ typeII) ∩ {q | 0 ≤ q 2}

theorem lu_chart :
    BijOn stateOf luData {q | allowed q ∧ 0 < q 5 ∧ 0 ≤ q 2} := by
  refine ⟨fun y hy => ⟨(allowed_iff _).mpr (stateOf_space y).1,(stateOf_space y).2,
    mul_nonneg (weight_pos y).le hy⟩,ratio_chart.injOn.mono (subset_univ _),?_⟩
  rintro q ⟨h,ha,hr⟩
  exact ⟨ratios q,div_nonneg hr ha.le,stateOf_ratios ((allowed_iff q).mp h) ha⟩

lemma lu_nonneg {g : ℝ → State} (hg : Path g) (hr : 0 ≤ g 0 2) (t : ℝ) :
    0 ≤ g t 2 := by
  rcases hr.eq_or_lt with he|hp
  · exact le_of_eq (scalar_zero isOpen_univ isPreconnected_univ
      (f := fun u => g u 2) (b := fun u => K (g u))
      (fun _ _ => (ck.comp hg.cont).continuousAt) (fun u _ => hg.R' u)
      (mem_univ 0) he.symm t trivial).symm
  · exact (hg.positive 2 K ck (fun q => rfl) hp t).le

lemma lu_density {U : Set Vec} (h₁ : positiveData ⊆ U) (h₂ : U ⊆ luData) :
    Dense ((Subtype.val : U → Vec) ⁻¹' basin) := by
  rw [Topology.IsInducing.subtypeVal.dense_iff, image_preimage_eq_inter_range, Subtype.range_val]
  have ho : IsOpen positiveData := isOpen_lt continuous_const (continuous_apply _)
  have incl : positiveData ⊆ closure (basin ∩ U) := by
    intro y hy
    exact (closure_mono (show positiveData ∩ basin ⊆ basin ∩ U from
      fun _ h => ⟨h.2,h₁ h.1⟩)) (ho.inter_closure ⟨hy,basin_dense y⟩)
  intro y
  apply closure_minimal incl isClosed_closure
  let f : ℝ → Vec := fun t i => y.val i + t
  have hc : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = y.val := by ext i; simp [f]
  have hl : Tendsto f (𝓝[>] 0) (𝓝 y.val) := h0 ▸ hc.continuousWithinAt
  apply mem_closure_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact add_pos_of_nonneg_of_pos (h₂ y.property) ht

/-- Genericity on the usual R₁ ≥ 0 data and on its open R₁ > 0 sector,
together with the signed restriction on every limit point. -/
theorem lu_sign_convention :
    (∀ U ∈ ({luData, positiveData} : Set (Set Vec)),
      IsGδ ((Subtype.val : U → Vec) ⁻¹' basin) ∧
      Dense ((Subtype.val : U → Vec) ⁻¹' basin) ∧
      (volume.restrict U) basinᶜ = 0) ∧
    closure (⋃ y ∈ basin ∩ luData, omegaSet (orbit y)) ⊆ luFace := by
  have h : positiveData ⊆ luData := fun y hy => (show (0:ℝ) < y 3 from hy).le
  constructor
  · intro U hU
    have hh : positiveData ⊆ U ∧ U ⊆ luData := by
      rcases hU with he|he
      · exact he.symm ▸ ⟨h,Subset.rfl⟩
      · have he' : U = positiveData := he
        exact he'.symm ▸ ⟨Subset.rfl,h⟩
    exact ⟨basin_gdelta.preimage continuous_subtype_val,lu_density hh.1 hh.2,
      le_antisymm ((Measure.restrict_le_self _).trans basin_full.le) (by exact bot_le)⟩
  · have hc : IsClosed {q : State | 0 ≤ q 2} := isClosed_le continuous_const (continuous_apply _)
    apply closure_minimal _ (closed_face.inter hc)
    refine iUnion₂_subset fun y hy q hq => ⟨?_,?_⟩
    · exact (membership (orbit_path y).ode (orbit_zero y)).mp hy.1 hq
    · have h0 : 0 ≤ orbit y 0 2 := by
        rw [orbit_zero]
        exact mul_nonneg (weight_pos y).le hy.2
      exact hc.mem_of_mapClusterPt hq (.of_forall (lu_nonneg (orbit_path y) h0))

end BianchiAttractor
