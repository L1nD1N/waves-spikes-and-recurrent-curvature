module
public import Bianchi32.Main
public import Mathlib.Topology.Baire.BaireMeasurable

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter

/-- Coordinate equivalence on the strictly positive sector used for
the open dense statements. In the last coordinate Lean uses R₁/A. -/
def positiveChart : Data ≃ₜ {q : State // allowed q ∧ 0 < q 5 ∧ 0 < q 2} where
  toFun d := ⟨stateOf d.val,(allowed_iff _).mpr (stateOf_space _).1,(stateOf_space _).2,
    mul_pos (weight_pos d.val) d.property⟩
  invFun q := ⟨ratios q.val,div_pos q.property.2.2 q.property.2.1⟩
  left_inv d := Subtype.ext (ratios_stateOf d.val)
  right_inv q := Subtype.ext (stateOf_ratios ((allowed_iff _).mp q.property.1) q.property.2.1)
  continuous_toFun := (stateOf_smooth.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (ratios_smooth.continuousOn.comp_continuous
    continuous_subtype_val (fun q => q.property.2.1)).subtype_mk _

/-- All solutions, with no restriction on the signed last ratio. -/
theorem solution_iff (y : Vec) (g : ℝ → State) :
    (g 0 = stateOf y ∧ LUOrbit g) ↔ g = orbit y := by
  constructor
  · rintro ⟨h0,hg⟩
    exact ((equations_match g).mp hg).ode.unique (orbit_path y).ode
      (h0.trans (orbit_zero y).symm)
  · rintro rfl
    exact ⟨orbit_zero _,(equations_match _).mpr (orbit_path _)⟩

/-- Exact algebraic form of the four named strata, including the sign. -/
theorem singles_exact : singles =
    {q : State | q ∈ space ∧ 0 ≤ q 2 ∧ q 5 = 0 ∧ q 2*q 3 = 0 ∧
        q 2*q 4 = 0 ∧ q 3*q 4 = 0} := by
  ext q
  have hn : 0 ≤ q 2 ↔ q 2 = 0 ∨ 0 < q 2 :=
    ⟨fun h => h.eq_or_lt.imp Eq.symm id,fun h => h.elim (fun h => h.ge) le_of_lt⟩
  simp only [singles,kasnerCircle,frameR1,frameR3,curvatureN,typeI,typeII,
    mem_union,mem_ofPred_eq,mul_eq_zero,hn]
  by_cases hr : q 2 = 0
  · simp [hr,ne_eq]; tauto
  · simp [hr,ne_eq]; tauto

theorem singles_closed : IsClosed singles := by
  rw [singles_exact]
  have hr : IsClosed {q : State | 0 ≤ q 2} := isClosed_le continuous_const (continuous_apply _)
  have ha : IsClosed {q : State | q 5 = 0} := isClosed_eq (continuous_apply _) continuous_const
  have hp (i j : Fin 6) : IsClosed {q : State | q i * q j = 0} :=
    isClosed_eq ((continuous_apply i).mul (continuous_apply j)) continuous_const
  exact space_compact.isClosed.inter (hr.inter (ha.inter
    ((hp 2 3).inter ((hp 2 4).inter (hp 3 4)))))

/-- The state-space topology, including the face R₁ = 0. -/
abbrev InitialState := {q : State // allowed q ∧ 0 < q 5 ∧ 0 ≤ q 2}

def initial (d : Data) : InitialState :=
  ⟨stateOf d.val,lu_chart.mapsTo (show d.val ∈ luData from
    (show 0 < d.val 3 from d.property).le)⟩

theorem initial_continuous : Continuous initial :=
  (continuous_subtype_val.comp positiveChart.continuous).subtype_mk _

theorem initial_open : IsOpenMap initial := by
  let f : InitialState → Vec := fun q => ratios q.val
  have hc : Continuous f := ratios_smooth.continuousOn.comp_continuous
    continuous_subtype_val (fun q => q.property.2.1)
  intro U hU
  have he : initial '' U = f ⁻¹' ((Subtype.val : Data → Vec) '' U) := by
    ext q
    constructor
    · rintro ⟨d,hd,rfl⟩
      exact ⟨d,hd,(ratios_stateOf _).symm⟩
    · rintro ⟨d,hd,he⟩
      refine ⟨d,hd,Subtype.ext ?_⟩
      change stateOf d.val = q.val
      rw [he]
      exact stateOf_ratios ((allowed_iff _).mp q.property.1) q.property.2.1
  rw [he]
  exact (data_open.isOpenMap_subtype_val U hU).preimage hc

/-- Union over the solutions themselves, with the original constraints
and all seven differential equations, including the redundant shear. -/
def limitsFrom (G : Set InitialState) : Set State :=
  {p | ∃ d ∈ G, ∃ g : ℝ → State,
    g 0 = d.val ∧ LUOrbit g ∧ MapClusterPt p atTop g}

/-- Every residual set in the source sign convention has a mixed past
limit, even before closing the union. There is no genericity assertion
relative to the boundary face alone. -/
theorem source_witness (G : Set InitialState) (hG : G ∈ residual InitialState) :
    ∃ p ∈ limitsFrom G, p ∈ mixedR1N ∧ 1/16 ≤ |p 2 * p 4| ∧ p ∉ singles := by
  have ht := tendsto_residual_of_isOpenMap initial_continuous initial_open
  have h : initial ⁻¹' G ∈ residual Data := ht hG
  obtain ⟨d,hd,⟨⟨g,⟨h0,hg⟩,_⟩,hall⟩⟩ :=
    (dense_of_mem_residual (inter_mem h mixed_for_equations)).nonempty
  obtain ⟨p,hp,hm,hs⟩ := hall g h0 hg
  refine ⟨p,⟨initial d,hd,g,h0,hg,hp⟩,hm,hs,?_⟩
  intro hi
  have hz : |p 2 * p 4| = 0 := single_zero hi
  linarith

theorem source_refutation :
    ¬∃ G : Set InitialState, G ∈ residual InitialState ∧ closure (limitsFrom G) ⊆ singles := by
  rintro ⟨G,hG,h⟩
  obtain ⟨_,hp,_,_,hn⟩ := source_witness G hG
  exact hn (h (subset_closure hp))

end Bianchi32
