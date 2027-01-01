module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Transport
open Bianchi32.Chamber Bianchi32.Flight Set Filter MeasureTheory
open scoped ENNReal Topology

/-! Late normalized centers. The deletion budget allows a second exclusion,
chosen *after* taking the closed limit set. This guarantees positive
four-dimensional volume for the limit centers themselves. -/

namespace Sampling

/-- Both the scale and the elapsed time must be large. -/
def lateCenters (D : Set Vec) (n : ℕ) : Set Center :=
  {c | ∃ (d : Data) (T : ℝ), (n : ℝ) ≤ T ∧ RayAt d T (c 0) (c 1) (c 2) (c 3) ∧
    ∃ x ∈ D, ∃ t : ℝ, (n : ℝ) ≤ t ∧ ∀ s : ℝ, orbit d.val s = orbit x (t+s)}

lemma lateCenters_anti (D : Set Vec) : Antitone (lateCenters D) := by
  intro m n hmn c hc
  obtain ⟨d,T,hT,hr,x,hx,t,ht,he⟩ := hc
  have h : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact ⟨d,T,h.trans hT,hr,x,hx,t,h.trans ht,he⟩

lemma realized_of_limit {D : Set Vec} {E : Set ℝ} {c : Center}
    (hg : Good E c) (hl : ∀ n : ℕ, c ∈ closure (lateCenters D n)) :
    Realized D (Transport.line (c 0) (c 1) (c 2) (c 3)) (wave (c 0)) := by
  have hi : Inside (Transport.line (c 0) (c 1) (c 2) (c 3)) := by
    intro i
    cases i
    · exact hg.2.2.2.1
    · exact hg.2.2.2.2.1
    · exact hg.2.2.2.2.2
  choose b hb hdist using fun n : ℕ =>
    Metric.mem_closure_iff.mp (hl n) (1 / ((n : ℝ) + 1)) (by positivity)
  have hc : Tendsto b atTop (𝓝 c) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  unfold lateCenters at hb
  simp only [mem_ofPred_eq] at hb
  choose d T hT hr hx using hb
  have ht : Tendsto T atTop atTop := tendsto_atTop_mono hT tendsto_natCast_atTop_atTop
  have h := tendsto_pi_nhds.mp hc
  exact ⟨hi,d,T,ht,Flight.ray_limit ht (h 0) (h 1) (h 2) (h 3) hr hi,hx⟩

/-- A fixed compact family has a late center outside every further
exceptional set of sufficiently small volume in the normalized chart. -/
lemma uniform_avoidance {O : Set Data} (Wn : Occ.Window O)
    {E : Set ℝ} (hE : E.Countable) :
    ∃ (C : Set Center) (ε : ℝ≥0∞), IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
      0 < ε ∧ ∀ V : Set Vec, volume V < ε → ∀ n : ℕ,
        ∃ c ∈ C, c ∈ lateCenters Wn.D n ∧ Occ.centerMap c ∉ V := by
  obtain ⟨B,hB,pick⟩ := Occ.pick_time Wn
  have hm : 0 < μ.real Wn.D := ENNReal.toReal_pos Wn.pos.ne' Wn.finite.ne
  obtain ⟨z,hz,hz'⟩ := exists_between (show 0 < min 1 (μ.real Wn.D / B) by positivity)
  have h1 := (lt_min_iff.mp hz').1.le
  have hb : B*z < μ.real Wn.D := (lt_div_iff₀' hB).mp (lt_min_iff.mp hz').2
  have ha := Occ.allowance_pos Wn hz
  let ε := ENNReal.ofReal (Occ.allowance Wn z / 2)
  have he : 0 < ε := ENNReal.ofReal_pos.mpr (half_pos ha)
  obtain ⟨U,C,_,hu,hc,hg,terminal⟩ :=
    Occ.terminal_centers hE (show 0 < z^5 by positivity) he
  refine ⟨C,ε,hc,hg,he,?_⟩
  intro V hv n
  have huv : volume (U ∪ V) ≤ ENNReal.ofReal (Occ.allowance Wn z) := by
    refine (measure_union_le U V).trans ((add_le_add hu.le hv.le).trans_eq ?_)
    unfold ε
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  let T := max (n : ℝ) (max (2*Wn.C) (1/z^5))
  have hn : (n : ℝ) ≤ T := le_max_left _ _
  have ht : 2*Wn.C ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT : 1 ≤ z^5*T := (div_le_iff₀' (by positivity : 0 < z^5)).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨t,b,ht',hsub,hb',hs⟩ := pick T z ht hz h1 hT _ huv
  have hne : ¬ Wn.D ⊆ b := fun h =>
    (hb'.trans_lt hb).ne (congrArg μ.real (Subset.antisymm hsub h))
  obtain ⟨x,hx,hxb⟩ := not_subset.mp hne
  obtain ⟨hupper,_,hw,hout⟩ := hs x hx hxb
  let d : Data := ⟨flow t x,flow_positive t (Wn.sector hx)⟩
  have hd : stateOf d.val = orbit x t := stateOf_flow x t
  obtain ⟨c,hc',heq,hr⟩ := terminal T d hT (by rw [hd]; exact hupper)
    (by rw [hd]; exact hw) (fun h => hout (Or.inl h))
  refine ⟨c,hc',⟨d,T,hn,hr,x,hx,t,hn.trans ht'.1,ratio_shift x t⟩,?_⟩
  rw [heq]
  exact fun h => hout (Or.inr h)

end Sampling

open Sampling

/-- A positive-volume compact set of realized centers, with the
exceptional backward directions chosen before the sampling. -/
theorem compact_sample_centers {O : Set Data} (Wn : Occ.Window O)
    {E : Set ℝ} (hE : E.Countable) :
    ∃ S : Set Center, IsCompact S ∧ volume S ≠ 0 ∧
      ∀ c ∈ S, Good E c ∧
        Realized Wn.D (Transport.line (c 0) (c 1) (c 2) (c 3)) (wave (c 0)) := by
  obtain ⟨C,ε,hC,hg,hε,avoid⟩ := uniform_avoidance Wn hE
  let S := C ∩ ⋂ n : ℕ, closure (lateCenters Wn.D n)
  have hc : IsCompact S := hC.inter_right (isClosed_iInter fun _ => isClosed_closure)
  refine ⟨S,hc,?_,fun c h =>
    ⟨hg c h.1,realized_of_limit (hg c h.1) (mem_iInter.mp h.2)⟩⟩
  intro hnull
  have hn : volume (Occ.centerMap '' S) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      Occ.centerMap_diff.differentiableOn hnull
  obtain ⟨V,hsub,ho,hv⟩ := (Occ.centerMap '' S).exists_isOpen_lt_of_lt
    (μ := volume) ε (by rwa [hn])
  choose b hb hlate hout using avoid V hv
  obtain ⟨c,hc',φ,hφ,hl⟩ := hC.tendsto_subseq hb
  have hmem : c ∈ S := by
    refine ⟨hc',mem_iInter.mpr fun n => mem_closure_of_tendsto hl ?_⟩
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hk
    exact lateCenters_anti Wn.D hk (hlate (φ k))
  have hnot : Occ.centerMap c ∉ V :=
    ho.isClosed_compl.mem_of_tendsto ((Occ.centerMap_diff.continuous.tendsto c).comp hl)
      (.of_forall fun k => hout (φ k))
  exact hnot (hsub ⟨c,hmem,rfl⟩)

theorem sample_centers (Wn : Occ.Window univ) :
    ∃ S : Set Transport.Center, MeasurableSet S ∧ volume S ≠ 0 ∧
      ∀ c ∈ S, Transport.Good Chamber.exceptional c ∧
        Realized Wn.D (Transport.line (c 0) (c 1) (c 2) (c 3)) (Transport.wave (c 0)) := by
  obtain ⟨S,hc,hv,hg⟩ := compact_sample_centers Wn Chamber.exceptional_countable
  exact ⟨S,hc.measurableSet,hv,hg⟩

end Bianchi51
