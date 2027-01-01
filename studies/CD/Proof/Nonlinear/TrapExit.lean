module
public import Nonlinear.TrapInterval
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

/-- An open half of the section, with a sign and a threshold. -/
def gate (δ σ c : ℝ) : Set State :=
  {q | 0 < q 5 ∧ Ready δ q ∧ c < σ * score q}

theorem gate_open (δ σ c : ℝ) : IsOpen (gate δ σ c) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨ha,h,hf⟩
  have ha' := amp_pos ha
  have hb := Bsq_pos ha
  have hc : ContinuousAt hh q := by
    exact (continuous_apply _).continuousAt.div
      (show Continuous Bianchi32.amp by unfold Bianchi32.amp Bsq; fun_prop).continuousAt ha'.ne'
  have he : ContinuousAt ee q := by
    exact ((continuous_apply _).continuousAt.pow 2).div
      (show Continuous Bsq by unfold Bsq; fun_prop).continuousAt hb.ne'
  have hs : ContinuousAt ss q := by
    exact ((continuous_apply _).continuousAt.mul
      (show Continuous Bianchi32.amp by unfold Bianchi32.amp Bsq; fun_prop).continuousAt).div
      (continuous_apply _).continuousAt ha.ne'
  have cs : ContinuousAt score q :=
    (continuousAt_const.add (hc.pow 2) |>.mul (hs.div hc h.1)).sub continuousAt_const
  have h₁ : ∀ᶠ p in 𝓝 q, 0 < p 5 :=
    (continuous_apply _).continuousAt.eventually_const_lt ha
  have h₂ : ∀ᶠ p in 𝓝 q, hh p ≠ 0 := hc.eventually_ne h.1
  have h₃ : ∀ᶠ p in 𝓝 q, Bsq p + p 2 ^ 2 < 1 / 100 :=
    (show Continuous (fun p : State => Bsq p + p 2 ^ 2) by unfold Bsq; fun_prop
    ).continuousAt.eventually_lt_const h.2.1
  have h₄ : ∀ᶠ p in 𝓝 q, 9 / 10 + 10 * Bsq p < zz p :=
    (show Continuous (fun p : State => zz p - (9 / 10 + 10 * Bsq p)) by
      unfold zz Bsq; fun_prop).continuousAt.eventually_const_lt (sub_pos.mpr h.2.2.1)
      |>.mono fun _ hp => sub_pos.mp hp
  have h₅ : ∀ᶠ p in 𝓝 q, 100 * Bsq p < δ * ee p :=
    ((continuousAt_const.mul he).sub
      (show Continuous (fun p : State => 100 * Bsq p) by unfold Bsq; fun_prop).continuousAt
      ).eventually_const_lt (sub_pos.mpr h.2.2.2) |>.mono fun _ hp => sub_pos.mp hp
  have h₆ : ∀ᶠ p in 𝓝 q, c < σ * score p := (continuousAt_const.mul cs).eventually_const_lt hf
  filter_upwards [h₁,h₂,h₃,h₄,h₅,h₆] with p ha hp hb hz he hf
  exact ⟨ha,⟨hp,hb,hz,he⟩,hf⟩

/-- A strict escape on the indicated side with the opposite barrier
strictly respected on the whole preceding closed interval. -/
def escapes (δ σ : ℝ) : Set Data :=
  {d | ∃ t : ℝ, 0 ≤ t ∧ orbit d.val t ∈ gate δ σ δ ∧
    ∀ s ∈ Icc 0 t, orbit d.val s ∈ gate δ σ (-δ)}

private theorem open_witness {D U : Type*} [TopologicalSpace D] [TopologicalSpace U]
    (f : D → ℝ → U) (hc : Continuous (Function.uncurry f)) {G H : Set U}
    (hG : IsOpen G) (hH : IsOpen H) :
    IsOpen {d : D | ∃ t : ℝ, 0 ≤ t ∧ f d t ∈ G ∧ ∀ s ∈ Icc 0 t, f d s ∈ H} := by
  rw [isOpen_iff_mem_nhds]
  rintro d ⟨t,ht,he,h⟩
  have hh : Continuous (fun y => f y t) := hc.comp (continuous_id.prodMk continuous_const)
  have hl : ∀ᶠ y in 𝓝 d, f y t ∈ G := hh.continuousAt (hG.mem_nhds he)
  obtain ⟨u,v,hu,_,hud,hv,hsub⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := d)) (isCompact_Icc (a := 0) (b := t))
      (hH.preimage hc)
      (by rintro ⟨e,s⟩ ⟨he,hs⟩; obtain rfl : e = d := he; exact h s hs)
  filter_upwards [hl, hu.mem_nhds (hud (mem_singleton _))] with y hy hyu
  exact ⟨t,ht,hy,fun s hs => hsub (show (y,s) ∈ u ×ˢ v from ⟨hyu,hv hs⟩)⟩

theorem escapes_open (δ σ : ℝ) : IsOpen (escapes δ σ) := by
  have hj : Continuous (fun z : Data × ℝ => (z.1.val,z.2)) := by fun_prop
  have hc := continuous_orbit_joint.comp hj
  exact open_witness (fun d : Data => orbit d.val) hc (gate_open δ σ δ) (gate_open δ σ (-δ))

theorem escapes_exclusive {δ : ℝ} {d : Data} (h : d ∈ escapes δ 1)
    (h' : d ∈ escapes δ (-1)) : False := by
  obtain ⟨t, ht, h₁, h₂⟩ := h
  obtain ⟨s, hs, h₃, h₄⟩ := h'
  rcases le_total s t with hst | hts
  · linarith only [h₃.2.2, (h₂ s ⟨hs,hst⟩).2.2]
  · linarith only [h₁.2.2, (h₄ t ⟨ht,hts⟩).2.2]

variable {d : Data} {t δ σ : ℝ}

theorem escape_at (hd : 0 < δ) (hs : δ ≤ 1 / 5)
    (sign : σ = 1 ∨ σ = -1) (ht : 0 ≤ t)
    (hr : Ready δ (orbit d.val t))
    (hprev : ∀ s ∈ Ico 0 t, orbit d.val s ∈ gate δ σ (-δ))
    (face : δ ≤ σ * score (orbit d.val t)) :
    d ∈ escapes δ σ := by
  have hq := Free.sector d t
  have hg : orbit d.val t ∈ gate δ σ (-δ) := ⟨hq.2.1,hr,by linarith⟩
  rcases face.eq_or_lt with he | he
  · have hp : 0 < σ * speed (orbit d.val t) := by
      rcases sign with rfl | rfl
      · simp only [one_mul] at he ⊢
        exact speed_upper hd hs hq ⟨hr,by linarith,he.ge⟩ he.symm
      · simp only [neg_one_mul] at he ⊢
        exact neg_pos.mpr (speed_lower hd hs hq ⟨hr,by linarith,by linarith⟩ (by linarith))
    have hc : ∀ᶠ s in 𝓝[>] t, orbit d.val s ∈ gate δ σ (-δ) :=
      ((orbit_path d.val).cont.continuousAt.eventually
        ((gate_open _ _ _).eventually_mem hg)).filter_mono nhdsWithin_le_nhds
    have hu : ∀ᶠ s in 𝓝[>] t, δ < σ * score (orbit d.val s) := by
      have hder := (deriv_score (d := d) hr.1).const_mul σ
      have hl := (hasDerivAt_iff_tendsto_slope_left_right.mp hder).2.eventually_const_lt hp
      filter_upwards [hl,self_mem_nhdsWithin] with s hst hts
      rw [he]
      exact (slope_pos_iff_of_le (le_of_lt (show t < s from hts))).mp hst
    obtain ⟨u,htu,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hc.and hu)
    have h₁ := hsub (right_mem_Ioc.mpr htu)
    refine ⟨u,ht.trans htu.le,⟨h₁.1.1,h₁.1.2.1,h₁.2⟩,?_⟩
    intro s hsu
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact hprev s ⟨hsu.1,hst⟩
    · exact hg
    · exact (hsub ⟨hts,hsu.2⟩).1
  · refine ⟨t,ht,⟨hq.2.1,hr,he⟩,?_⟩
    intro s hst
    rcases hst.2.eq_or_lt with rfl | hlt
    · exact hg
    · exact hprev s ⟨hst.1,hlt⟩

end Nonlinear.Trap
