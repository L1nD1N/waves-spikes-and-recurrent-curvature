module
public import Bianchi51.Main

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open BianchiZero BianchiPast BianchiAttractor MeasureTheory

/-- Capture with respect to the four-volume class, stated for actual
solutions and requiring that a unique complete solution exists. -/
def Captures (K : Set State) : Prop :=
  ∀ᵐ x ∂volume, x ∈ luData →
    (∃! g : ℝ → State, g 0 = stateOf x ∧ LUOrbit g) ∧
    ∀ g : ℝ → State, g 0 = stateOf x → LUOrbit g → omegaSet g ⊆ K

/-- Two-sided invariance, with existence at every point. -/
def Invariant (K : Set State) : Prop :=
  ∀ z ∈ K, (∃! g : ℝ → State, g 0 = z ∧ LUOrbit g) ∧
    ∀ g : ℝ → State, g 0 = z → LUOrbit g → ∀ t : ℝ, g t ∈ K

theorem typical_equations :
    ∀ᵐ x ∂volume, x ∈ luData →
      (∃! g : ℝ → State, g 0 = stateOf x ∧ LUOrbit g) ∧
      ∀ g : ℝ → State, g 0 = stateOf x → LUOrbit g →
        omegaSet g ∪ flip '' omegaSet g = singles := by
  filter_upwards [typical_attractor] with x hx hd
  refine ⟨⟨orbit x,(solution_iff _ _).mpr rfl,fun _ hg => (solution_iff _ _).mp hg⟩,?_⟩
  intro g h0 hg
  rw [(solution_iff _ _).mp ⟨h0,hg⟩]
  exact hx hd

theorem paired_capture {K : Set State} (hc : Captures K) :
    ∃ x ∈ positiveData, omegaSet (orbit x) ∪ omegaSet (orbit (flipVec x)) = singles ∧
      omegaSet (orbit x) ⊆ K ∧ omegaSet (orbit (flipVec x)) ⊆ K := by
  have ha : ∀ᵐ x ∂volume, x ∈ luData → omegaSet (orbit x) ⊆ K := by
    filter_upwards [hc] with x hx hd
    exact (hx hd).2 _ (orbit_zero _) ((equations_match _).mpr (orbit_path _))
  have hh := (ha.and (flipVec_preserving.quasiMeasurePreserving.ae ha)).and typical_attractor
  have hp := data_open.measure_pos volume (show positiveData.Nonempty from
    ⟨fun _ => 1,show (0:ℝ) < 1 from zero_lt_one⟩)
  by_contra hn
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp hh)
  rintro x hx ⟨⟨h,h'⟩,he⟩
  have hu : x ∈ luData := (show 0 < x 3 from hx).le
  exact hn ⟨x,hx,(paired_limits x).symm.trans (he hu),h hu,h' hu⟩

theorem singles_captures : Captures singles := by
  filter_upwards [typical_equations] with x hx hd
  refine ⟨(hx hd).1,fun g h0 hg => ?_⟩
  exact ((hx hd).2 g h0 hg) ▸ subset_union_left

/-- The lower bound does not require the competing set to be closed,
invariant, measurable or sign symmetric. -/
theorem least_capture : IsLeast {K : Set State | Captures K} singles := by
  refine ⟨singles_captures,?_⟩
  intro K hk
  obtain ⟨x,_,he,h₁,h₂⟩ := paired_capture hk
  rw [←he]
  exact union_subset h₁ h₂

/-- The infimum over full families is attained without a closure. -/
theorem exact_family :
    ∃ G : Set InitialState, volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' G} = 0 ∧
      limitsFrom G = singles := by
  obtain ⟨G,hG,hsub⟩ := source_measure
  exact ⟨G,hG,Subset.antisymm (subset_closure.trans hsub) (unavoidable hG)⟩

theorem singles_invariant : Invariant singles := by
  obtain ⟨G,_,he⟩ := exact_family
  intro z hz
  rw [←he] at hz
  obtain ⟨d,hd,f,h0,hf,hz⟩ := hz
  have hp := (equations_match _).mp hf
  obtain ⟨g,hg,hg0⟩ := path_through (hp.limit_in hz)
  refine ⟨⟨g,⟨hg0,(equations_match _).mpr hg⟩,?_⟩,?_⟩
  · rintro k ⟨hk0,hk⟩
    exact ((equations_match _).mp hk).ode.unique hg.ode (hk0.trans hg0.symm)
  · intro k hk0 hk t
    rw [←he]
    exact ⟨d,hd,f,h0,hf,Acc.along hp ((equations_match _).mp hk) (by rwa [hk0]) t⟩

/-- The smallest closed invariant set capturing almost all past limit sets. -/
theorem least_attractor :
    IsLeast {K : Set State | IsClosed K ∧ Invariant K ∧ Captures K} singles :=
  ⟨⟨singles_closed,singles_invariant,singles_captures⟩, fun _ hk => least_capture.2 hk.2.2⟩

end Bianchi51
