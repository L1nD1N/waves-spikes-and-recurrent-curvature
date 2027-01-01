module
public import Transition.PassageBase
import Transition.JointCompact

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Wall Filter Set
open scoped Real Topology

/-! Compactness of the balanced free frames at a fixed cut. The
large-argument oscillations can depend on the ultrafilter. No common
oscillatory phase is required for the eight entries of the table. -/

variable {m t : ℝ} {κ : ℕ → ℝ} {l : Filter ℕ} {F : ℝ → Jet}

private def Column (m t : ℝ) (κ : ℕ → ℝ) (l : Filter ℕ) (F : ℝ → Jet) : Prop :=
  ∃ u v : ℝ,
    Tendsto (fun i => zoom (κ i) * weight m (κ i) * (F (zin (κ i) t)).val) l (𝓝 u) ∧
    Tendsto (fun i => weight m (κ i) / zoom (κ i) * (F (zin (κ i) t)).rate) l (𝓝 v)

private lemma assemble {b : ℝ → Frame}
    (h₀ : Column m t κ l (fun z => (b z).zero.J))
    (h₁ : Column m t κ l (fun z => (b z).zero.Y))
    (h₂ : Column m t κ l (fun z => (b z).trans.J))
    (h₃ : Column m t κ l (fun z => (b z).trans.Y)) :
    ∃ T : Table, Tendsto (fun i => profile m (κ i) b (zin (κ i) t)) l (𝓝 T) := by
  obtain ⟨u₀,v₀,hu₀,hv₀⟩ := h₀
  obtain ⟨u₁,v₁,hu₁,hv₁⟩ := h₁
  obtain ⟨u₂,v₂,hu₂,hv₂⟩ := h₂
  obtain ⟨u₃,v₃,hu₃,hv₃⟩ := h₃
  refine ⟨(![u₀,u₁,u₂,u₃], ![v₀,v₁,v₂,v₃]), ?_⟩
  simp only [profile, table]
  refine Tendsto.prodMk_nhds ?_ ?_
  · apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact hu₀
    · exact hu₁
    · exact hu₂
    · exact hu₃
  · apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact hv₀
    · exact hv₁
    · exact hv₂
    · exact hv₃

private lemma finite_column {k a : ℝ} (hk : 0 < k) (hc : Tendsto κ l (𝓝 k))
    (hd : JetAt a (fun s => F (waveNumber 1 s)) (-Real.log (zin k t))) :
    Column m t κ l F := by
  have hp := zin_pos hk t
  have hz : Tendsto (fun i => zin (κ i) t) l (𝓝 (zin k t)) := hc.mul_const _
  have ht := (hz.log hp.ne').neg
  have hv := hd.1.continuousAt.tendsto.comp ht
  have hr := hd.2.continuousAt.tendsto.comp ht
  simp only [waveNumber, neg_neg, Real.exp_log hp, one_mul] at hv hr
  have hg : Tendsto (fun i => zoom (κ i)) l (𝓝 (zoom k)) :=
    (tendsto_const_nhds.max hc).sqrt
  have hw : Tendsto (fun i => weight m (κ i)) l (𝓝 (weight m k)) :=
    tendsto_const_nhds.min (hc.rpow_const (Or.inl hk.ne'))
  have hn : zoom k ≠ 0 :=
    (Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 k))).ne'
  refine ⟨_, _, ((hg.mul hw).mul hv).congr' ?_, ((hw.div hg hn).mul hr).congr' ?_⟩
  all_goals
    filter_upwards [hz.eventually (lt_mem_nhds hp)] with i hi
    simp only [Function.comp_apply, neg_neg, Real.exp_log hi, Pi.div_apply]

private lemma compact_scalar {f : Ultrafilter ℕ} {g : ℝ → ℝ} {z : ℕ → ℝ}
    (hg : bounded g) (hz : Tendsto z (f : Filter ℕ) atTop) :
    ∃ x : ℝ, Tendsto (fun i => g (z i)) (f : Filter ℕ) (𝓝 x) := by
  obtain ⟨C,hC⟩ := hg.bound
  have hi : ∀ᶠ i in (f : Filter ℕ), g (z i) ∈ Icc (-C) C := by
    filter_upwards [hz.eventually hC] with i hi
    simpa only [Real.norm_eq_abs, abs_one, mul_one, abs_le, mem_Icc] using hi
  obtain ⟨x, _, hx⟩ := Joint.bounded_limit hi
  exact ⟨x, hx⟩

private lemma high_column {f : Ultrafilter ℕ} (hm : 0 < m)
    (hc : Tendsto κ (f : Filter ℕ) atTop) (hf : Oscillatory F) :
    Column m t κ (f : Filter ℕ) F := by
  have hz : Tendsto (fun i => zin (κ i) t) (f : Filter ℕ) atTop :=
    hc.atTop_mul_const (Real.exp_pos _)
  obtain ⟨u,hu⟩ := compact_scalar hf.val hz
  obtain ⟨v,hv⟩ := compact_scalar hf.rate hz
  have hp := Real.exp_pos t
  refine ⟨_, _, (hu.div_const (√(Real.exp t))).congr' ?_,
    (hv.mul_const (√(Real.exp t))).congr' ?_⟩
  all_goals
    filter_upwards [hc.eventually (eventually_ge_atTop 1)] with i hi
    have hki := zero_lt_one.trans_le hi
    simp only [zoom, weight, max_eq_right hi, min_eq_left (Real.one_le_rpow hi hm.le),
      zin, Real.sqrt_mul hki.le]
    field_simp


private def AtZero (m : ℝ) (F : ℝ → Jet) : Prop :=
  ∃ u v : ℝ,
    Tendsto (fun z => z ^ m * (F z).val) (𝓝[>] 0) (𝓝 u) ∧
    Tendsto (fun z => z ^ m * (F z).rate) (𝓝[>] 0) (𝓝 v)

private lemma zero_long {a : ℝ} (hm : 0 < m) (hf : SmallZero F a) :
    AtZero m F := by
  have hp : Tendsto (fun z : ℝ => z ^ m) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hm.ne'] using
      (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const (p := m) (Or.inr hm.le)
  have he := hp.sub (tendsto_log_mul_rpow_nhdsGT_zero hm)
  rw [sub_zero] at he
  refine ⟨_, _, (hf.val.isBoundedUnder_le.smul_tendsto_zero he).congr' ?_, hp.mul hf.rate⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)]
    with z hz hz'
  have hn : 0 < 1 - Real.log z :=
    sub_pos.mpr ((Real.log_nonpos (le_of_lt hz) (le_of_lt hz')).trans_lt zero_lt_one)
  simp only [smul_eq_mul]
  field_simp

private lemma zero_trans {c : ℝ} (hf : SmallTrans m F c) :
    AtZero m F := by
  have ht : Tendsto (fun z : ℝ => 1 - Real.log z) (𝓝[>] 0) atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (1-r))]
      with z hz
    exact le_sub_comm.mpr hz
  have hd := hf.rate.div_atTop ht
  refine ⟨c, _, hf.val, (hd.add (hf.val.const_mul m)).congr' ?_⟩
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with z hz
  rw [mul_div_cancel_left₀ _ (ne_of_gt hz)]
  ring

private lemma low_column (hm : 0 < m) (hc : Tendsto κ l (𝓝[>] 0))
    (hf : AtZero m F) : Column m t κ l F := by
  obtain ⟨u,v,hu,hv⟩ := hf
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp hc
  have hz : Tendsto (fun i => zin (κ i) t) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp.mono (fun _ hi => zin_pos hi _)⟩
    simpa only [zin,zero_mul] using h0.mul_const (Real.exp t)
  refine ⟨_, _, ((hu.comp hz).const_mul (decay m t)).congr' ?_,
    ((hv.comp hz).const_mul (decay m t)).congr' ?_⟩
  all_goals
    filter_upwards [hp, h0.eventually_le_const zero_lt_one] with i hi hi'
    have hki : 0 < κ i := hi
    simp only [Function.comp_apply, zoom, weight, max_eq_left hi', Real.sqrt_one,
      min_eq_right (Real.rpow_le_one hki.le hi' hm.le), one_mul, div_one]
    rw [Crossover.zin_pow hki m t]
    ring

/-- At every fixed cut the balanced profiles have a finite limit along
any ultrafilter of eventually positive frequencies. -/
theorem profile_limit {m : ℝ} {b : ℝ → Frame} (h : Joint.Basis m b)
    (t : ℝ) (κ : ℕ → ℝ) (f : Ultrafilter ℕ) (hk : ∀ᶠ i in (f : Filter ℕ), 0 < κ i) :
    ∃ T : Table, Tendsto (fun i => profile m (κ i) b (zin (κ i) t)) (f : Filter ℕ) (𝓝 T) := by
  rcases Joint.positive_cases hk with hTop | h0 | ⟨k,hk',hc⟩
  · exact assemble (high_column h.pos hTop h.scalar.largeJ)
      (high_column h.pos hTop h.scalar.largeY)
      (high_column h.pos hTop h.scalar.largeJm)
      (high_column h.pos hTop h.scalar.largeYm)
  · exact assemble (low_column h.pos h0 (zero_long h.pos h.scalar.smallJ))
      (low_column h.pos h0 (zero_long h.pos h.scalar.smallY))
      (low_column h.pos h0 (zero_trans h.scalar.smallJm))
      (low_column h.pos h0 (zero_trans h.scalar.smallYm))
  · have hd := h.ode 1 one_pos (-Real.log (zin k t))
    exact assemble (finite_column hk' hc hd.zeroJ)
      (finite_column hk' hc hd.zeroY)
      (finite_column hk' hc hd.transJ)
      (finite_column hk' hc hd.transY)

end Transition.Passage
