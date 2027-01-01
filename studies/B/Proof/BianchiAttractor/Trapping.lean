module
public import BianchiAttractor.Sign

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! A tilted threshold avoids differentiation of a minimum on the switching
locus. Once the amplitude is small it stays uniformly small for all past time. -/

variable {g : ℝ → State} {k t : ℝ}

lemma a_pos (hg : Path g) (ha : 0 < g 0 5) (t : ℝ) : 0 < g t 5 :=
  hg.positive 5 rate (by unfold rate; fun_prop)
    (fun q => dA_id q) ha t

def threshold (g : ℝ → State) (k t : ℝ) := (k + Real.exp (-t))*g t 5

def clear (g : ℝ → State) (k : ℝ) : Set ℝ :=
  {t | threshold g k t ≤ outer (g t) ∧ threshold g k t ≤ inner (g t)}

lemma threshold_deriv (hg : Path g) (k t : ℝ) :
    HasDerivAt (threshold g k)
      (rate (g t)*threshold g k t - Real.exp (-t)*g t 5) t := by
  convert! (((hasDerivAt_id' t).neg.exp.const_add k).mul (hg.A' t)) using 1
  simp only [dA,threshold,rate,Pi.neg_apply]
  ring

lemma outer_bounds {q : State} (hs : q ∈ space) : 4 ≤ outer q ∧ outer q ≤ 8 := by
  unfold outer
  constructor <;> linarith [abs_le.mp (p_bound hs)]

lemma clear_small (hg : Path g) (ha : 0 < g 0 5)
    (hk : 1000000000000000000000 ≤ k) (ht : threshold g k t ≤ outer (g t)) :
    Small (g t) := by
  have hp := a_pos hg ha t
  refine ⟨hg.stays t,hp,?_⟩
  unfold threshold at ht
  linarith only [ht,(outer_bounds (hg.stays t)).2,mul_pos (Real.exp_pos (-t)) hp,
    mul_le_mul_of_nonneg_right hk hp.le]

lemma closed_clear (hg : Path g) (ha : 0 < g 0 5) (hk : 1000000000000000000000 ≤ k) :
    IsClosed (clear g k) := by
  have hc : Continuous (threshold g k) :=
    continuous_iff_continuousAt.mpr fun t => (threshold_deriv hg k t).continuousAt
  have ho : Continuous (fun t => outer (g t)) :=
    continuous_iff_continuousAt.mpr fun t => (outer_deriv hg t).continuousAt
  apply (isClosed_le hc ho).isClosed_le hc.continuousOn
  intro t ht
  have hh := (clear_small hg ha hk ht).divisor
  exact (inner_deriv hg t (by linarith)).continuousAt.continuousWithinAt

lemma stay_above {u v : ℝ → ℝ} {a b : ℝ}
    (hu : HasDerivAt u a t) (hv : HasDerivAt v b t)
    (he : u t ≤ v t) (hs : u t = v t → a < b) :
    ∀ᶠ s in 𝓝[>] t, u s ≤ v s := by
  rcases he.eq_or_lt with he|he
  · have hh := (((hv.sub hu).tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually
      (lt_mem_nhds (sub_pos.mpr (hs he))))
    filter_upwards [hh,self_mem_nhdsWithin] with s hst hi
    have ht : t < s := hi
    rw [slope_def_field, Pi.sub_apply, Pi.sub_apply, he,sub_self,sub_zero] at hst
    exact (sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ht)).mp hst)).le
  · exact ((hu.continuousAt.eventually_lt hv.continuousAt he).mono
      fun _ h => le_of_lt h).filter_mono nhdsWithin_le_nhds

lemma step_clear (hg : Path g) (ha : 0 < g 0 5) (hk : 1000000000000000000000 ≤ k)
    (ht : t ∈ clear g k) : ∀ᶠ s in 𝓝[>] t, s ∈ clear g k := by
  have h := clear_small hg ha hk ht.1
  have hp := mul_pos (Real.exp_pos (-t)) h.pos
  have hd := threshold_deriv hg k t
  apply Filter.Eventually.and
  · apply stay_above hd (outer_deriv hg t) ht.1
    intro he
    rw [he]
    linarith only [h.outer_sign (he ▸ ht.2),hp]
  · apply stay_above hd (inner_deriv hg t (by linarith [h.divisor])) ht.2
    intro he
    rw [he]
    linarith only [h.inner_sign (he ▸ ht.1),hp]

lemma stays_clear (hg : Path g) (ha : 0 < g 0 5) (hk : 1000000000000000000000 ≤ k)
    {s : ℝ} (hs : s ∈ clear g k) (ht : s ≤ t) : t ∈ clear g k := by
  obtain ⟨w,hw⟩ := (isCompact_Icc.inter_right (closed_clear hg ha hk) :
    IsCompact (Icc s t ∩ clear g k)).exists_isGreatest ⟨s,⟨le_rfl,ht⟩,hs⟩
  rcases hw.1.1.2.eq_or_lt with he|hlt
  · exact he ▸ hw.1.2
  obtain ⟨y,hy,hy',hy''⟩ := ((step_clear hg ha hk hw.1.2).and
    (show ∀ᶠ y in 𝓝[>] w, y ∈ Ioo w t from Ioo_mem_nhdsGT hlt)).exists
  exact (hy'.not_ge (hw.2 ⟨⟨hw.1.1.1.trans hy'.le,hy''.le⟩,hy⟩)).elim

theorem no_return (hg : Path g) (ha : 0 < g 0 5)
    (hk : 1000000000000000000000 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (he : g s 5 ≤ 1/k) (ht : s ≤ t) : g t 5 ≤ 8/k := by
  have hkp : 0 < k := by linarith
  have hb : k*g s 5 ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hkp).mp he
  have ha' := a_pos hg ha s
  have h1 : g s 5 ≤ 1 := by nlinarith only [hk,hb,ha']
  have hh : threshold g k s ≤ 2 := by
    unfold threshold
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
    nlinarith only [hb,h1,mul_le_mul_of_nonneg_right h2 ha'.le]
  have ho : threshold g k s ≤ outer (g s) := by linarith [(outer_bounds (hg.stays s)).1]
  have h := clear_small hg ha hk ho
  have hi : threshold g k s ≤ inner (g s) := by
    linarith only [h.branches.1,(outer_bounds (hg.stays s)).1,Dpos (hg.stays s),hh,h.tiny]
  have hu := (stays_clear hg ha hk (s := s) ⟨ho,hi⟩ ht).1
  unfold threshold at hu
  rw [le_div_iff₀ hkp]
  linarith only [hu,(outer_bounds (hg.stays t)).2,mul_pos (Real.exp_pos (-t)) (a_pos hg ha t)]

theorem decay (hg : Path g) (ha : 0 < g 0 5)
    (hl : ∀ ε : ℝ, 0 < ε → ∃ t ≥ 0, g t 5 < ε) :
    Tendsto (fun t => g t 5) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,hk⟩ := exists_gt (max (8/ε) 1000000000000000000000)
  have hk' := (le_max_right _ _).trans hk.le
  have hp : 0 < k := by linarith
  obtain ⟨s,hs,hh⟩ := hl (1/k) (by positivity)
  have ht : 8/k < ε := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ he).mp ((le_max_left _ _).trans_lt hk)
  filter_upwards [eventually_ge_atTop s] with t hst
  rw [Real.dist_eq,sub_zero,abs_of_pos (a_pos hg ha t)]
  exact (no_return hg ha hk' hs hh.le hst).trans_lt ht

end BianchiAttractor

