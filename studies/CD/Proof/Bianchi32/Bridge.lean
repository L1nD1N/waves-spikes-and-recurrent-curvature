module
public import Bianchi32.Boundary

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric Lane
open scoped Topology

/-! The connection with the analytic part of the proof. A connected set of
incoming data with strict inequalities at its two ends suffices. No cut time,
simultaneous activation or recurrence is assumed in this input. -/

def earlyM (d : Incoming) := 16 * (mm (run d 0) - edge) < vv (run d 0) - edge
def earlyV (d : Incoming) := 16 * (vv (run d 0) - edge) < mm (run d 0) - edge

def reached (O : Set Data) (N : ℕ) (d : Incoming) : Prop :=
  ∃ x ∈ O, ∃ t : ℝ, N < t ∧ d.val.val = ratios (orbit x.val t)

def Access : Prop :=
  ∀ O : Set Data, IsOpen O → O.Nonempty → ∀ N : ℕ, ∃ C : Set Incoming,
    IsPreconnected C ∧ (∀ d ∈ C, reached O N d ∧ 8*(N:ℝ) < level (run d 0)) ∧
    (∃ d ∈ C, earlyM d) ∧ (∃ d ∈ C, earlyV d)

/-- No asymptotic or billiard hypothesis is required to synchronize one
incoming connected family in the exact equations. -/
theorem synchronize {C : Set Incoming} (hc : IsPreconnected C)
    (hm : ∃ d ∈ C, earlyM d) (hv : ∃ d ∈ C, earlyV d) :
    ∃ d ∈ C, ∃ t : ℝ, CutAt (run d) t ∧ mm (run d t) = edge ∧ vv (run d t) = edge ∧
      1/16 < strength (run d t) := by
  obtain ⟨a,ha,ham⟩ := hm
  obtain ⟨b,hb,hbv⟩ := hv
  have ha' : cutDiff a < 0 := sub_neg.mpr
    ((cut_order (run_path a) (run_a a) (run_r a) (run_entry a) (time_spec a)).1 ham)
  have hb' : 0 < cutDiff b := sub_pos.mpr
    ((cut_order (run_path b) (run_a b) (run_r b) (run_entry b) (time_spec b)).2 hbv)
  obtain ⟨d,hd,he⟩ := hc.intermediate_value ha hb cutDiff_cont.continuousOn
    (show (0:ℝ) ∈ Icc (cutDiff a) (cutDiff b) from ⟨ha'.le,hb'.le⟩)
  have hh : mm (run d (cutTime d)) = vv (run d (cutTime d)) := sub_eq_zero.mp he
  have hn := (time_spec d).2.1
  unfold level at hn
  rw [←hh,min_self,sub_eq_zero] at hn
  exact ⟨d,hd,cutTime d,time_spec d,hn,hh.symm.trans hn,
    cut_simultaneous (run_path d) (run_a d) (run_r d) (run_entry d) (time_spec d) hh⟩

theorem dense_near_of_access (h : Access) (N : ℕ) : Dense (near N) := by
  rw [dense_iff_inter_open]
  intro O ho hn
  obtain ⟨C,hc,hr,hm,hv⟩ := h O ho hn N
  obtain ⟨d,hd,t,ht,_,_,hp⟩ := synchronize hc hm hv
  obtain ⟨⟨x,hx,s,hs,he⟩,hl⟩ := hr d hd
  have hb := boundary_control (run_path d) (run_a d) (run_r d) (run_entry d) ht hl
  refine ⟨x,hx,s+t,by linarith [ht.1],?_⟩
  unfold run at hp hb
  rw [he,ratio_shift] at hp hb
  exact ⟨hp,hb⟩

theorem late_of_access (h : Access) : StrongShots (1/16) := by
  intro O ho hn N
  obtain ⟨x,hx,t,ht,hg,_⟩ := dense_iff_inter_open.mp (dense_near_of_access h N) O ho hn
  exact ⟨x,hx,t,ht,hg⟩

theorem mixed_of_access (h : Access) :
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q} ∈
      residual Data := by
  refine mem_residual.mpr ⟨⋂ n : ℕ, near n, fun _ hd => limit_near hd,
    IsGδ.iInter (fun n => (open_near n).isGδ),?_⟩
  exact dense_iInter_of_isOpen open_near (dense_near_of_access h)

/-- Formal implication. The construction of Access is in the paper. -/
theorem conclusion_of_access (h : Access) :
    (IsGδ (repeats (1/16)) ∧ Dense (repeats (1/16)) ∧ repeats (1/16) ∈ residual Data) ∧
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q} ∈
      residual Data ∧ ¬ BaireInclusion := by
  have hs := late_of_access h
  have hp : (0:ℝ) < 1/16 := by norm_num
  exact ⟨residual_of_shots hs,mixed_of_access h,refutation_of_shots hp hs⟩

end Bianchi32

