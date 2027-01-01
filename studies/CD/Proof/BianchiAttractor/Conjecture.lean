module
public import BianchiAttractor.Sector

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric MeasureTheory
open scoped Topology

/-! Full right-hand side of Lappicy--Uggla, arXiv:2410.10375v3,
Conjecture 3.1. The six strata use Section 2.3 and the convention (13).
No assertion of recurrence in any individual stratum is made. -/

def kasnerCircle : Set State := {q | q ∈ typeI ∧ q 2 = 0 ∧ q 3 = 0}
def frameR1 : Set State := {q | q ∈ typeI ∧ 0 < q 2 ∧ q 3 = 0}
def frameR3 : Set State := {q | q ∈ typeI ∧ q 2 = 0 ∧ q 3 ≠ 0}
def doubleFrame : Set State := {q | q ∈ typeI ∧ 0 < q 2 ∧ q 3 ≠ 0}
def curvatureN : Set State := {q | q ∈ typeII ∧ q 2 = 0}
def mixedR1N : Set State := {q | q ∈ typeII ∧ 0 < q 2}

def network : Set State :=
  kasnerCircle ∪ frameR1 ∪ frameR3 ∪ doubleFrame ∪ curvatureN ∪ mixedR1N

theorem network_exact : luFace = network := by
  ext q
  simp only [luFace,network,kasnerCircle,frameR1,frameR3,doubleFrame,curvatureN,
    mixedR1N,mem_union,mem_inter_iff,mem_ofPred_eq]
  have hs : 0 ≤ q 2 ↔ q 2 = 0 ∨ 0 < q 2 :=
    ⟨fun h => h.eq_or_lt.imp Eq.symm id,fun h => h.elim (fun e => e.ge) le_of_lt⟩
  rw [hs]
  by_cases hb : q 3 = 0 <;> simp only [hb,ne_eq,not_true_eq_false,not_false_eq_true]
    <;> tauto

/-- Union of past limit sets over all solutions from the specified generic data. -/
def pastLimits : Set State :=
  {p | ∃ y ∈ basin ∩ luData, ∃ g : ℝ → State,
    g 0 = stateOf y ∧ LUOrbit g ∧ p ∈ omegaSet g}

theorem pastLimits_subset : closure pastLimits ⊆ network := by
  rw [← network_exact]
  refine (closure_mono ?_).trans lu_sign_convention.2
  rintro p ⟨y,hy,g,h0,hg,hp⟩
  have he := ((equations_match g).mp hg).ode.unique (orbit_path y).ode
    (h0.trans (orbit_zero y).symm)
  exact mem_iUnion₂_of_mem hy (show p ∈ omegaSet (orbit y) from he ▸ hp)

lemma sector_membership {y : Vec} (hy : y ∈ luData)
    {g : ℝ → State} (h0 : g 0 = stateOf y) (hg : LUOrbit g) :
    y ∈ basin ↔ omegaSet g ⊆ network := by
  constructor
  · intro hx p hp
    exact pastLimits_subset (subset_closure ⟨y,⟨hx,hy⟩,g,h0,hg,hp⟩)
  · intro hs
    rw [← network_exact] at hs
    exact (membership ((equations_match g).mp hg).ode h0).mpr fun p hp => (hs hp).1

lemma approach_network {g : ℝ → State} (hg : LUOrbit g) (hs : omegaSet g ⊆ network) :
    Tendsto (fun t => infDist (g t) network) atTop (𝓝 0) :=
  ((equations_match g).mp hg).lim_val (continuous_infDist_pt network)
    fun _ hp => infDist_zero_of_mem (hs hp)

/-- Generic inclusion for the original equations, with the six sets of v3.
Genericity is relative to each half-space, using restricted four-volume.
The equivalence is exact, with no choice of representative solution. -/
theorem conjecture_3_1 :
    BijOn stateOf luData {q | allowed q ∧ 0 < q 5 ∧ 0 ≤ q 2} ∧
    luFace = network ∧ closure pastLimits ⊆ luFace ∧
    (∀ U ∈ ({luData, positiveData} : Set (Set Vec)),
      IsGδ ((Subtype.val : U → Vec) ⁻¹' basin) ∧
      Dense ((Subtype.val : U → Vec) ⁻¹' basin) ∧
      ((Subtype.val : U → Vec) ⁻¹' basin) ∈ residual U ∧
      (volume.restrict U) basinᶜ = 0) ∧
    (∀ y : Vec, ∀ s : ℝ, ratios (orbit y s) ∈ basin ↔ y ∈ basin) ∧
    (∀ y ∈ luData, (∃! g : ℝ → State, g 0 = stateOf y ∧ LUOrbit g) ∧
      ∀ g : ℝ → State, g 0 = stateOf y → LUOrbit g →
        (∀ t, 0 < g t 5 ∧ 0 ≤ g t 2) ∧
        (y ∈ basin ↔ omegaSet g ⊆ network) ∧
        (y ∈ basin → (omegaSet g).Nonempty ∧ omegaSet g ⊆ network ∧
          Tendsto (fun t => g t 5) atTop (𝓝 0) ∧
          Tendsto (fun t => g t 3 * g t 4) atTop (𝓝 0) ∧
          Tendsto (fun t => infDist (g t) network) atTop (𝓝 0))) := by
  refine ⟨lu_chart,network_exact,network_exact.symm ▸ pastLimits_subset,?_,basin_invariant,?_⟩
  · intro U hU
    obtain ⟨hg,hd,hm⟩ := lu_sign_convention.1 U hU
    exact ⟨hg,hd,residual_of_dense_Gδ hg hd,hm⟩
  · intro y hy
    obtain ⟨hex,hall⟩ := lu_attractor.2.2.2.2.2 y
    refine ⟨hex,?_⟩
    intro g h0 hg
    have hp := (equations_match g).mp hg
    have ha := lu_chart.mapsTo hy
    have hmem := sector_membership hy h0 hg
    refine ⟨fun t => ⟨a_pos hp (h0.symm ▸ ha.2.1) t,
      lu_nonneg hp (h0.symm ▸ ha.2.2) t⟩,hmem,?_⟩
    intro hx
    obtain ⟨_,_,hn,_,hl,hb,_⟩ := (hall g h0 hg).mp hx
    exact ⟨hn,hmem.mp hx,hl,hb,approach_network hg (hmem.mp hx)⟩

end BianchiAttractor
