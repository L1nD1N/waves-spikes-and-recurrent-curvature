module
public import Bianchi32.LogWalls

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology

/-! Topological reduction from strong shots. The module Bridge verifies this
input conditionally on access to connected families of incoming states. -/

abbrev Data := ↥positiveData

def singles : Set State := kasnerCircle ∪ frameR1 ∪ frameR3 ∪ curvatureN
def strength (q : State) := |q 2 * q 4|
def amplitude (d : Data) (t : ℝ) := strength (orbit d.val t)
def late (ε : ℝ) (N : ℕ) : Set Data := {d | ∃ t : ℝ, N < t ∧ ε < amplitude d t}
def repeats (ε : ℝ) : Set Data := ⋂ N : ℕ, late ε N

def StrongShots (ε : ℝ) : Prop :=
  ∀ O : Set Data, IsOpen O → O.Nonempty → ∀ N : ℕ, ∃ d ∈ O, ∃ t : ℝ,
    N < t ∧ ε < amplitude d t

/-- An orbit limit inclusion using *any* residual subset of positive data. -/
def BaireInclusion : Prop :=
  ∃ A : Set Data, A ∈ residual Data ∧
    ∀ d ∈ A, omegaSet (orbit d.val) ⊆ singles

theorem single_zero {q : State} (h : q ∈ singles) : strength q = 0 := by
  rcases h with ((h|h)|h)|h
  · simp [strength,h.2.1]
  · simp [strength,h.1.2.2]
  · simp [strength,h.2.1]
  · simp [strength,h.2]

theorem data_open : IsOpen positiveData := isOpen_lt continuous_const (continuous_apply _)
instance : BaireSpace Data := data_open.baireSpace
instance : Nonempty Data := ⟨⟨fun _ => 1,by show (0:ℝ) < 1; norm_num⟩⟩

@[fun_prop] theorem continuous_strength : Continuous strength := by unfold strength; fun_prop

theorem open_late (ε : ℝ) (N : ℕ) : IsOpen (late ε N) := by
  rw [isOpen_iff_mem_nhds]
  rintro d ⟨t,ht,ha⟩
  have hc : Continuous (fun x : Data => amplitude x t) :=
    continuous_strength.comp ((continuous_orbit t).comp continuous_subtype_val)
  exact mem_of_superset ((isOpen_lt continuous_const hc).mem_nhds ha)
    (fun x hx => ⟨t,ht,hx⟩)

theorem residual_of_shots {ε : ℝ} (h : StrongShots ε) :
    IsGδ (repeats ε) ∧ Dense (repeats ε) ∧ repeats ε ∈ residual Data := by
  have ho : IsGδ (repeats ε) := IsGδ.iInter (fun n => (open_late ε n).isGδ)
  have hd : Dense (repeats ε) := by
    apply dense_iInter_of_isOpen (open_late ε)
    intro N
    rw [dense_iff_inter_open]
    intro O ho hn
    obtain ⟨d,hdo,ht⟩ := h O ho hn N
    exact ⟨d,hdo,ht⟩
  exact ⟨ho,hd,mem_residual.mpr ⟨_,Subset.rfl,ho,hd⟩⟩

theorem limit_strength {ε : ℝ} {d : Data} (h : d ∈ repeats ε) :
    ∃ q ∈ omegaSet (orbit d.val), ε ≤ strength q := by
  have hf : ∃ᶠ t in atTop, orbit d.val t ∈ space ∩ {q | ε ≤ strength q} := by
    rw [frequently_atTop]
    intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨s,hs,hg⟩ := mem_iInter.mp h n
    exact ⟨s, (hn.trans hs).le,(orbit_path _).stays _,hg.le⟩
  obtain ⟨q,hq,hc⟩ := (space_compact.inter_right
    (isClosed_le continuous_const continuous_strength)).exists_mapClusterPt_of_frequently hf
  exact ⟨q,hc,hq.2⟩

theorem refutation_of_shots {ε : ℝ} (he : 0 < ε) (h : StrongShots ε) :
    ¬ BaireInclusion := by
  rintro ⟨A,hA,hgood⟩
  obtain ⟨d,hd,hrep⟩ := (dense_of_mem_residual
    (inter_mem hA (residual_of_shots h).2.2)).nonempty
  obtain ⟨q,hq,hl⟩ := limit_strength hrep
  exact he.not_ge (hl.trans_eq (single_zero (hgood d hd hq)))

theorem mixed_residual_of_shots {ε : ℝ} (he : 0 < ε) (h : StrongShots ε) :
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ ε ≤ strength q} ∈
      residual Data := by
  obtain ⟨ho,hd,_⟩ := lu_sign_convention.1 positiveData (by simp)
  have hb : (Subtype.val : Data → Vec) ⁻¹' basin ∈ residual Data :=
    mem_residual.mpr ⟨_,Subset.rfl,ho,hd⟩
  refine mem_of_superset (inter_mem hb (residual_of_shots h).2.2) ?_
  rintro d ⟨hbas,hrep⟩
  obtain ⟨q,hq,hl⟩ := limit_strength hrep
  have hin : d.val ∈ luData := (show 0 < d.val 3 from d.property).le
  have hface := lu_sign_convention.2 (subset_closure
    (mem_iUnion₂_of_mem (show d.val ∈ basin ∩ luData from ⟨hbas,hin⟩) hq))
  have hr : q 2 ≠ 0 := by
    intro hz; exact (he.trans_le hl).ne (by simp [strength,hz])
  have hn : q 4 ≠ 0 := by
    intro hz; exact (he.trans_le hl).ne (by simp [strength,hz])
  rcases hface with ⟨hI|hII,hs⟩
  · exact (hn hI.2.2).elim
  · exact ⟨q,hq,⟨hII,lt_of_le_of_ne hs (Ne.symm hr)⟩,hl⟩

end Bianchi32

