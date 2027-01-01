module
public import BianchiAttractor.Generic

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! Generic attraction to the type I and II boundary in the expanding
exceptional vacuum system. Time is oriented towards the initial singularity.
Only inclusion is asserted for the generic limit set. -/

open MeasureTheory

def typeI : Set State := {q | q ∈ space ∧ q 5 = 0 ∧ q 4 = 0}
def typeII : Set State := {q | q ∈ space ∧ q 5 = 0 ∧ q 3 = 0 ∧ q 4 ≠ 0}
def faceSet := typeI ∪ typeII

theorem face_exact : faceSet = {q | q ∈ space ∧ q 5 = 0} := by
  ext q
  constructor
  · rintro (⟨hs,ha,_⟩|⟨hs,ha,_⟩) <;> exact ⟨hs,ha⟩
  rintro ⟨hs,ha⟩
  by_cases hn : q 4 = 0
  · exact Or.inl ⟨hs,ha,hn⟩
  have hc := hs.2
  simp [codazzi,ha,hn] at hc
  exact Or.inr ⟨hs,ha,hc,hn⟩

theorem closed_face : IsClosed faceSet := by
  rw [face_exact]
  exact space_compact.isClosed.inter (isClosed_eq (continuous_apply _) continuous_const)

theorem face_invariant {f : ℝ → State} (h : Path f) (h0 : f 0 ∈ faceSet) :
    ∀ t, f t ∈ faceSet := by
  rw [face_exact] at *
  have hc : Continuous (fun t => rate (f t)) := (show Continuous rate by
    unfold rate; fun_prop).comp h.cont
  exact fun t => ⟨h.stays t,scalar_zero isOpen_univ isPreconnected_univ
    (f := fun u => f u 5) (b := fun u => rate (f u)) (fun _ _ => hc.continuousAt)
    (fun s _ => h.A' s) (mem_univ 0) h0.2 t trivial⟩

def omegaSet (f : ℝ → State) : Set State := {q | Acc f q}

theorem face_iff {f : ℝ → State} (h : Path f) :
    omegaSet f ⊆ faceSet ↔ Tendsto (fun t => f t 5) atTop (𝓝 0) := by
  rw [face_exact]
  exact ⟨fun hs => h.lim_val (continuous_apply 5) (fun _ hp => (hs hp).2),
    fun hl _ hp => ⟨h.limit_in hp,Acc.val hp (continuous_apply 5) hl⟩⟩

theorem approach {f : ℝ → State} (h : Path f) (he : omegaSet f ⊆ faceSet) :
    Tendsto (fun t => infDist (f t) faceSet) atTop (𝓝 0) :=
  h.lim_val (continuous_infDist_pt faceSet) fun _ hp => infDist_zero_of_mem (he hp)

theorem codazzi_limit {f : ℝ → State} (h : Path f) (he : omegaSet f ⊆ faceSet) :
    Tendsto (fun t => f t 3 * f t 4) atTop (𝓝 0) := by
  apply h.lim_val (v := fun q => q 3*q 4) (by fun_prop)
  intro q hq
  rcases he hq with ⟨_,_,hn⟩|⟨_,_,hb,_⟩
  · exact mul_eq_zero_of_right _ hn
  · exact mul_eq_zero_of_left hb _

/-- The good set has no hidden dependence on the choice of trajectory. -/
theorem membership {f : ℝ → State} {y : Vec} (h : IsOrbit f) (h0 : f 0 = stateOf y) :
    y ∈ basin ↔ omegaSet f ⊆ faceSet := by
  have he := h.unique (orbit_path y).ode (h0.trans (orbit_zero y).symm)
  rw [he,face_iff (orbit_path y)]
  rfl

/-- Even the closure of the union of the generic limit sets stays on the face. -/
def genericLimits := closure (⋃ y ∈ basin, omegaSet (orbit y))

theorem generic_inclusion : genericLimits ⊆ typeI ∪ typeII := by
  apply closure_minimal _ closed_face
  exact iUnion₂_subset fun y hy => (membership (orbit_path y).ode (orbit_zero y)).mp hy

def Conclusion (f : ℝ → State) : Prop :=
  Path f ∧ (∀ t, 0 < f t 5) ∧ (omegaSet f).Nonempty ∧ omegaSet f ⊆ typeI ∪ typeII ∧
  Tendsto (fun t => f t 5) atTop (𝓝 0) ∧
  Tendsto (fun t => f t 3*f t 4) atTop (𝓝 0) ∧
  Tendsto (fun t => infDist (f t) (typeI ∪ typeII)) atTop (𝓝 0)

theorem conclusion {y : Vec} (hy : y ∈ basin) {f : ℝ → State}
    (h : IsOrbit f) (h0 : f 0 = stateOf y) : Conclusion f := by
  have he := (membership h h0).mp hy
  have ha : 0 < f 0 5 := h0.symm ▸ (stateOf_space y).2
  have hp : Path f := ⟨h,h.stays (h0.symm ▸ (stateOf_space y).1)⟩
  exact ⟨hp,a_pos hp ha,hp.has_acc,he,(face_iff hp).mp he,codazzi_limit hp he,approach hp he⟩

/-- Inclusion in Conjecture 3.1 (Lappicy and Uggla, arXiv:2410.10375v3), with both
measure-theoretic and Baire genericity in the global ratio chart. -/
theorem generic_attractor :
    IsGδ basin ∧ Dense basin ∧ basin ∈ residual Vec ∧ volume basinᶜ = 0 ∧
    IsMeagre basinᶜ ∧ genericLimits ⊆ typeI ∪ typeII ∧
    (∀ y : Vec, ∃! f : ℝ → State, f 0 = stateOf y ∧ IsOrbit f) ∧
    ∀ y ∈ basin, ∀ f : ℝ → State, f 0 = stateOf y → IsOrbit f → Conclusion f :=
  ⟨basin_gdelta,basin_dense,basin_residual,basin_full,basin_meagre_compl,generic_inclusion,
   fun y => orbit_exists_unique (stateOf_space y).1,fun _ hy _ h0 hf => conclusion hy hf h0⟩

end BianchiAttractor

