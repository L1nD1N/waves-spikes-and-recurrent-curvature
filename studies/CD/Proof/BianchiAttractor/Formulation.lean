module
public import BianchiAttractor.Main

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The link to the original equations (9), (10a–g), (11a–c) of
Lappicy and Uggla. The second shear is reconstructed by (11c).
All seven differential equations are checked, including the redundant one. -/

open MeasureTheory

def second (q : State) := -q 0-q 1

def shearSq (q : State) :=
  (q 0^2+second q^2+q 1^2)/6 + q 2^2 + q 3^2

def allowed (q : State) : Prop :=
  1-shearSq q-q 4^2-q 5^2 = 0 ∧ 2*q 3*q 4+q 0*q 5 = 0 ∧ q 0+second q+q 1 = 0

def rhs (q : State) : State :=
  ![2*(1-shearSq q)*q 0-6*q 3^2+8*q 4^2,
    2*(1-shearSq q)*q 1+6*q 2^2-4*q 4^2-3*q 5^2,
    (2*(1-shearSq q)+second q-q 1)*q 2,
    (2*(1-shearSq q)+q 0-second q)*q 3-4*q 4*q 5,
    -2*(shearSq q+q 0)*q 4+3*q 3*q 5,
    -(2*shearSq q-q 1)*q 5]

def secondRhs (q : State) :=
  2*(1-shearSq q)*second q+6*q 3^2-6*q 2^2-4*q 4^2+3*q 5^2

def LUOrbit (g : ℝ → State) : Prop :=
  ∀ t, allowed (g t) ∧ HasDerivAt g (rhs (g t)) t ∧
    HasDerivAt (fun s => second (g s)) (secondRhs (g t)) t

lemma allowed_iff (q : State) : allowed q ↔ q ∈ space := by
  change allowed q ↔ gauss q = 0 ∧ codazzi q = 0
  unfold allowed shearSq second gauss codazzi
  constructor
  · rintro ⟨h,hc,_⟩
    exact ⟨by linear_combination -3*h,hc⟩
  · rintro ⟨h,hc⟩
    exact ⟨by linear_combination -h/3,hc,by ring⟩

lemma rhs_match {q : State} (h : allowed q) : rhs q = field q := by
  have he : shearSq q = 1-radial q := by unfold radial; linarith [h.1]
  ext i
  fin_cases i <;> simp [rhs,field,he,second] <;> ring_nf <;> simp

theorem equations_match (g : ℝ → State) : LUOrbit g ↔ Path g := by
  constructor
  · exact fun h => ⟨fun t => rhs_match (h t).1 ▸ (h t).2.1,fun t => (allowed_iff _).mp (h t).1⟩
  intro h t
  have ha := (allowed_iff _).mpr (h.stays t)
  refine ⟨ha,by rw [rhs_match ha]; exact h.ode t,?_⟩
  have he : shearSq (g t) = 1-radial (g t) := by unfold radial; linarith [ha.1]
  convert! (h.at_i t 0).neg.sub (h.at_i t 1) using 1
  simp [secondRhs,second,he,field]
  ring

theorem ratio_chart : BijOn stateOf univ {q | allowed q ∧ 0 < q 5} := by
  refine ⟨fun y _ => ⟨(allowed_iff _).mpr (stateOf_space y).1,(stateOf_space y).2⟩,?_,?_⟩
  · intro y _ z _ he
    simpa only [ratios_stateOf] using congrArg ratios he
  · rintro q ⟨h,ha⟩
    exact ⟨ratios q,mem_univ _,stateOf_ratios ((allowed_iff q).mp h) ha⟩

theorem lu_attractor :
    IsGδ basin ∧ Dense basin ∧ volume basinᶜ = 0 ∧ IsMeagre basinᶜ ∧
    genericLimits ⊆ typeI ∪ typeII ∧
    ∀ y : Vec, (∃! g : ℝ → State, g 0 = stateOf y ∧ LUOrbit g) ∧
      ∀ g : ℝ → State, g 0 = stateOf y → LUOrbit g → (y ∈ basin ↔ Conclusion g) := by
  refine ⟨basin_gdelta,basin_dense,basin_full,basin_meagre_compl,generic_inclusion,fun y => ?_⟩
  constructor
  · refine ⟨orbit y,⟨orbit_zero y,(equations_match _).mpr (orbit_path y)⟩,?_⟩
    rintro g ⟨h0,h⟩
    exact ((equations_match _).mp h).ode.unique (orbit_path y).ode (h0.trans (orbit_zero y).symm)
  · intro g h0 h
    have hg := ((equations_match _).mp h).ode
    exact ⟨fun hy => conclusion hy hg h0,fun c => (membership hg h0).mpr c.2.2.2.1⟩

end BianchiAttractor

