module
public import Nonlinear.TrapExit

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

variable {d : Data} {t δ σ : ℝ}

theorem gate_band {q : State}
    (h : q ∈ gate δ 1 (-δ) ∩ gate δ (-1) (-δ)) : Band δ q :=
  ⟨h.1.2.1,by linarith only [h.1.2.2],by linarith only [h.2.2.2]⟩

theorem captured (hd : 0 < δ) (hs : δ ≤ 1 / 5)
    (h0 : Ready δ (orbit d.val 0))
    (hup : d ∉ escapes δ 1) (hlo : d ∉ escapes δ (-1)) :
    ∀ t : ℝ, 0 ≤ t → Band δ (orbit d.val t) := by
  let G := gate δ 1 (-δ) ∩ gate δ (-1) (-δ)
  have ho : IsOpen G := (gate_open _ _ _).inter (gate_open _ _ _)
  let A := Ici (0 : ℝ) ∩ (orbit d.val ⁻¹' G)ᶜ
  have hc : IsClosed A :=
    isClosed_Ici.inter (ho.preimage (orbit_path d.val).cont).isClosed_compl
  have hb : BddBelow A := ⟨0, fun _ ht => ht.1⟩
  suffices h : ¬ A.Nonempty from fun t ht =>
    gate_band (by by_contra hf; exact h ⟨t,ht,hf⟩)
  intro hne
  obtain ⟨t,ht,hle⟩ : ∃ t, IsLeast A t := ⟨_,hc.isLeast_csInf hne hb⟩
  have prev (s : ℝ) (hst : s ∈ Ico 0 t) : orbit d.val s ∈ G := by
    by_contra hf
    exact hst.2.not_ge (hle (show s ∈ A from ⟨hst.1,hf⟩))
  have hr := preserve hd hs h0 ht.1 fun s hst => gate_band (prev s ⟨hst.1.le,hst.2⟩)
  have hu : 1 * score (orbit d.val t) < δ :=
    lt_of_not_ge fun hf => hup
      (escape_at hd hs (.inl rfl) ht.1 hr (fun s hst => (prev s hst).1) hf)
  have hl : -1 * score (orbit d.val t) < δ :=
    lt_of_not_ge fun hf => hlo
      (escape_at hd hs (.inr rfl) ht.1 hr (fun s hst => (prev s hst).2) hf)
  have ha := (Free.sector d t).2.1
  exact ht.2 (show orbit d.val t ∈ G from
    ⟨⟨ha,hr,by linarith⟩,⟨ha,hr,by linarith⟩⟩)

theorem shoot {I : Type*} [TopologicalSpace I] [PreconnectedSpace I]
    {d : I → Data} (cd : Continuous d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / 5)
    (ready : ∀ i, Ready δ (orbit (d i).val 0)) {i j : I}
    (upper : δ ≤ score (orbit (d i).val 0))
    (lower : score (orbit (d j).val 0) ≤ -δ) :
    ∃ k, ∀ t : ℝ, 0 ≤ t → Band δ (orbit (d k).val t) := by
  have hu : d i ∈ escapes δ 1 :=
    escape_at hδ hsmall (.inl rfl) le_rfl (ready i)
      (by simp) (by linarith)
  have hl : d j ∈ escapes δ (-1) :=
    escape_at hδ hsmall (.inr rfl) le_rfl (ready j)
      (by simp) (by linarith)
  have h : ¬ univ ⊆ d ⁻¹' escapes δ 1 ∪ d ⁻¹' escapes δ (-1) := by
    intro hcov
    obtain ⟨p,_,hp,hq⟩ := isPreconnected_univ _ _
      ((escapes_open _ _).preimage cd) ((escapes_open _ _).preimage cd)
      hcov ⟨i,mem_univ _,hu⟩ ⟨j,mem_univ _,hl⟩
    exact escapes_exclusive hp hq
  obtain ⟨k,_,hn⟩ := not_subset.mp h
  exact ⟨k,captured hδ hsmall (ready k) (fun h => hn (.inl h)) (fun h => hn (.inr h))⟩

end Nonlinear.Trap
