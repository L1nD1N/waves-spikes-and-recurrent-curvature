module
public import Bianchi32.Activation

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology

/-! First arrival at either wall. No assumption of the existence of cut times. -/

variable {q : State} {f : ℝ → State} {t : ℝ}

lemma first_zero {g : ℝ → ℝ} (hc : Continuous g) (h0 : 0 < g 0)
    (ht : 0 ≤ t) (hn : g t ≤ 0) :
    ∃ b, 0 < b ∧ b ≤ t ∧ g b = 0 ∧ ∀ s ∈ Ico 0 b, 0 < g s := by
  obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right (isClosed_le hc continuous_const) :
    IsCompact (Icc 0 t ∩ {s | g s ≤ 0})).exists_isLeast ⟨t,⟨ht,le_rfl⟩,hn⟩
  have hp : ∀ s ∈ Ico 0 b, 0 < g s := by
    intro s hs
    by_contra! h
    exact hs.2.not_ge (hb.2 ⟨⟨hs.1,hs.2.le.trans hb.1.1.2⟩,h⟩)
  have he : g b = 0 := by
    obtain ⟨c,hc',hz⟩ := intermediate_value_Icc' hb.1.1.1 hc.continuousOn
      (show (0:ℝ) ∈ Icc (g b) (g 0) from ⟨hb.1.2,h0.le⟩)
    rcases hc'.2.eq_or_lt with he|hl
    · exact he ▸ hz
    · exact ((hp c ⟨hc'.1,hl⟩).ne' hz).elim
  exact ⟨b,lt_of_le_of_ne hb.1.1.1 (fun e => h0.ne' (e.symm ▸ he)),hb.1.1.2,he,hp⟩

namespace Lane

variable (i : Lane) (h : Path f) (ha : ∀ s, 0 < f s 5)
    (hr : ∀ s, 0 < f s 2)
include h ha hr

theorem monotone_potential (ht : 0 ≤ t)
    (hne : ∀ s ∈ Icc 0 t, i.slope (f s) ≤ 0) :
    i.potential (f 0) ≤ i.potential (f t) := by
  have hd : Differentiable ℝ (fun s => i.potential (f s)) :=
    fun s => (i.potential_deriv h ha hr s).differentiableAt
  have mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    hd.continuous.continuousOn hd.differentiableOn
    (fun s hs => i.potential_nondecreasing h ha hr s (hne s (interior_subset hs)))
  exact mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

theorem stays_negative (ht : 0 ≤ t)
    (hi : i.slope (f 0) < -3/2)
    (hl : ∀ s ∈ Icc 0 t, edge ≤ i.logWall (f s)) :
    i.slope (f t) < -3/4 := by
  have h0 : 9/4 < i.potential (f 0) := by
    have hu : 0 < i.size (f 0) := by rw [size_exp i (ha 0) (hr 0)]; positivity
    unfold potential
    nlinarith only [hi,hu,sq_nonneg (i.slope (f 0)+3/2)]
  by_contra! hn
  have hc : Continuous (fun s => -(i.slope (f s))-3/4) :=
    ((continuous_iff_continuousAt.mpr fun s => (i.slope_deriv h s).continuousAt).neg).sub
      continuous_const
  obtain ⟨b,hb,hbt,hz,hpos⟩ := first_zero hc (by linarith) ht (by linarith)
  have hne : ∀ s ∈ Icc 0 b, i.slope (f s) ≤ 0 := by
    rintro s ⟨hs,h'⟩
    rcases h'.eq_or_lt with e|e
    · subst s; linarith
    have := hpos s ⟨hs,e⟩
    linarith
  have h1 := h0.trans_le (i.monotone_potential h ha hr hb.le hne)
  have h2 := i.size_cut (ha b) (hr b) (hl b ⟨hb.le,hbt⟩)
  have h3 : i.slope (f b) = -3/4 := by linarith
  unfold potential at h1
  rw [h3] at h1
  linarith

theorem travel (ht : 0 ≤ t) (hi : i.slope (f 0) < -3/2)
    (hl : ∀ s ∈ Icc 0 t, edge ≤ i.logWall (f s)) :
    i.logWall (f 0)-8*t ≤ i.logWall (f t) ∧
    i.logWall (f t) ≤ i.logWall (f 0) - 3*t/4 := by
  rcases ht.eq_or_lt with e|e
  · subst t; simp
  have hd := fun s => i.log_deriv h (ha s) (hr s)
  have hc : Continuous (fun s => i.logWall (f s)) :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨w,hw,heq⟩ := exists_hasDerivAt_eq_slope (fun s => i.logWall (f s))
    (fun s => i.speed (f s)) e hc.continuousOn (fun s _ => hd s)
  have hn := i.stays_negative h ha hr hw.1.le hi (fun s hs => hl s ⟨hs.1,hs.2.trans hw.2.le⟩)
  have hb := i.speed_bound (h.stays w) (ha w)
  rw [sub_zero,eq_div_iff e.ne'] at heq
  constructor
  · linarith only [heq,mul_le_mul_of_nonneg_right hb.1 ht]
  · linarith only [heq,mul_le_mul_of_nonneg_right (hb.2.1.trans hn.le) ht]

end Lane

open Lane

def start (q : State) : Prop :=
  edge < mm q ∧ edge < vv q ∧ frame.slope q < -3/2 ∧ curve.slope q < -3/2

def level (q : State) : ℝ := min (mm q) (vv q) - edge
def CutAt (f : ℝ → State) (t : ℝ) : Prop :=
  0 < t ∧ level (f t) = 0 ∧ ∀ s ∈ Ico 0 t, 0 < level (f s)

lemma start_level (hi : start q) : 0 < level q :=
  sub_pos.mpr (lt_min hi.1 hi.2.1)

theorem cut_bounds (hc : CutAt f t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    edge ≤ mm (f s) ∧ edge ≤ vv (f s) := by
  apply le_min_iff.mp
  rw [←sub_nonneg]
  change 0 ≤ level (f s)
  rcases hs.2.eq_or_lt with e|e
  · exact e.symm ▸ hc.2.1.ge
  · exact (hc.2.2 _ ⟨hs.1,e⟩).le

theorem cut_exists (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) : ∃ t, CutAt f t := by
  let T := 2*(mm (f 0) - edge)
  have ht : 0 < T := by unfold T; linarith [hi.1]
  have hc : Continuous (fun s => level (f s)) :=
    ((continuous_iff_continuousAt.mpr fun s => (derivM h (hr s)).continuousAt).min
       (continuous_iff_continuousAt.mpr fun s => (derivV h (ha s)).continuousAt)).sub
         continuous_const
  have he : ∃ s ∈ Icc 0 T, level (f s) ≤ 0 := by
    by_contra! hn
    have hl : ∀ s ∈ Icc 0 T, edge ≤ frame.logWall (f s) := by
      intro s hs
      exact ((sub_pos.mp (hn s hs)).trans_le (min_le_left _ _)).le
    have hu := (frame.travel h ha hr ht.le hi.2.2.1 hl).2
    have hh := hl T (right_mem_Icc.mpr ht.le)
    simp only [logWall,T] at hh hu
    linarith [hi.1]
  obtain ⟨s,hs,hle⟩ := he
  obtain ⟨t,ht,_,he,hp⟩ := first_zero hc (start_level hi) hs.1 hle
  exact ⟨t,ht,he,hp⟩

end Bianchi32

