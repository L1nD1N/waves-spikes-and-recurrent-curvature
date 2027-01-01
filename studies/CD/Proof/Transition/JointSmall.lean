module
public import Transition.JointBase

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter
open scoped Matrix Real Topology

/-! Small outgoing arguments y = κ exp(-L) in two coordinate systems.
For κ ≤ 1 truncate the common logarithmic phase at x = 1.
For κ ≥ 1 retain the unscaled coordinates and the factor κ⁻ᵐ. -/

variable {m : ℝ} {b : ℝ → Frame} {κ L : ℕ → ℝ} {l : Filter ℕ}

private lemma truncated_log {u t : ℝ} (hu : 0 < u) (hs : u ≤ 1) (ht : 0 ≤ t) :
    let D := Real.log (min 1 (zin u t)) - Real.log (zout u t)
    0 ≤ D ∧ D ≤ -Real.log (zout u t) ∧ D ≤ 2*t := by
  have hy := zout_pos hu t
  have hyx : zout u t ≤ zin u t :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hu.le
  have hy1 : zout u t ≤ 1 :=
    (mul_le_of_le_one_right hu.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))).trans hs
  have hz : zout u t ≤ min 1 (zin u t) := le_min hy1 hyx
  have hm := Real.log_nonpos (hy.le.trans hz) (min_le_left _ _)
  have he := Real.log_le_log (hy.trans_le hz) (min_le_right _ _)
  refine ⟨sub_nonneg.mpr (Real.log_le_log hy hz),?_,?_⟩
  · linarith
  · apply (sub_le_sub he le_rfl).trans
    simp only [zin,zout,Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith

theorem plus_small (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1) :
    Tendsto (fun i => plus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l
      (𝓝 (outAt m 1)) := by
  let x := fun i => min 1 (zin (κ i) (L i))
  let y := fun i => zout (κ i) (L i)
  let D := fun i => Real.log (x i) - Real.log (y i)
  have hy : Tendsto y l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hk.mono fun i hi => zout_pos hi _⟩
    refine squeeze_zero_norm' ?_ (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL)
    filter_upwards [hk,hs] with i hi hi'
    rw [Real.norm_eq_abs,abs_of_pos (zout_pos hi (L i))]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hi'
  have hd : ∀ᶠ i in l, 0 ≤ D i ∧ D i ≤ -Real.log (y i) ∧ D i ≤ 2*L i := by
    filter_upwards [hk,hs,hL.eventually (eventually_ge_atTop 0)] with i hi hi' ht
    exact truncated_log hi hi' ht
  have ht : Tendsto (fun i => D i*decay m (L i)) l (𝓝 0) := by
    have hh := ((weighted_zero (decay_fast h.pos)).comp hL).const_mul 2
    rw [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [hd] with i hi
    have hp : 0 < decay m (L i) := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hi.1 hp.le)]
    simpa only [Function.comp_apply,mul_assoc] using mul_le_mul_of_nonneg_right hi.2.2 hp.le
  obtain ⟨_,hb⟩ := h.near
  have he := edge_matrix_limit true m (hb.outgoing (x := x) hy ((decay_zero h.pos).comp hL)
    (.of_forall fun _ => rfl) (hd.mono fun _ hi => ⟨hi.1,hi.2.1⟩) ht)
  rw [outAt,mul_one,←reduced_out]
  refine he.congr' ?_
  filter_upwards [hk] with i hi
  exact (plus_edge m (phaseAt (zin (κ i) (L i))) (L i) hi (hb.valid _ (zout_pos hi _))).symm

private lemma first_raw {u : ℕ → ℝ} {a : ℝ} {f : ℝ → Jet} (hf : SmallZero f a)
    (hy : Tendsto u l (𝓝[>] 0)) {g : ℕ → ℝ}
    (hg : Tendsto (fun i => (1-Real.log (u i))*g i) l (𝓝 0)) :
    Tendsto (fun i => (f (u i)).val*g i) l (𝓝 0) := by
  have hh := (hf.val.comp_tendsto hy).isBoundedUnder_le.smul_tendsto_zero hg
  refine hh.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hy).2,
    (tendsto_nhdsWithin_iff.mp hy).1.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  have hn : 0 < 1-Real.log (u i) :=
    sub_pos.mpr ((Real.log_nonpos (le_of_lt hi) (le_of_lt hi')).trans_lt zero_lt_one)
  simp only [Function.comp_apply,smul_eq_mul]
  field_simp

private lemma second_raw {a c : ℝ} {g : ℝ → Jet} (h : Basis m b)
    (hg : SmallTrans m g c) (hk : ∀ᶠ i in l, 1 ≤ κ i)
    (hy : Tendsto (fun i => zout (κ i) (L i)) l (𝓝[>] 0))
    (ha : Tendsto (fun i => ((κ i)^m)⁻¹) l (𝓝 a)) :
    Second l (fun i => (b (zout (κ i) (L i))).zero)
      (fun i => oriented true m (decay m (L i)) (g (zout (κ i) (L i)))) (c*a) := by
  let y := fun i => zout (κ i) (L i)
  let v := fun i => oriented true m (decay m (L i)) (g (y i))
  have hr : Tendsto (fun i => (1-Real.log (y i))*(v i).rate) l (𝓝 0) := by
    refine (zero_mul_limit (hg.rate.comp hy) ha).congr' ?_
    filter_upwards [hk] with i hi
    have hu := zero_lt_one.trans_le hi
    have hn := Real.rpow_pos_of_pos hu m
    simp only [v,y,oriented,Crossover.sign,ite_true,one_mul,Function.comp_apply,zout_pow hu]
    field_simp
  refine ⟨?_,first_raw h.scalar.smallJ hy hr,first_raw h.scalar.smallY hy hr⟩
  refine ((hg.val.comp hy).mul ha).congr' ?_
  filter_upwards [hk] with i hi
  have hu := zero_lt_one.trans_le hi
  have hn := Real.rpow_pos_of_pos hu m
  simp only [oriented,Function.comp_apply,zout_pow hu]
  field_simp

theorem plain_small (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 1 ≤ κ i) (hy : Tendsto (fun i => zout (κ i) (L i)) l (𝓝[>] 0))
    {a : ℝ} (ha : Tendsto (fun i => ((κ i)^m)⁻¹) l (𝓝 a)) :
    Tendsto (fun i => E true m 0 (decay m (L i)) (b (zout (κ i) (L i)))) l
      (𝓝 (outAt m a)) := by
  let y := fun i => zout (κ i) (L i)
  have ht : Tendsto (fun i => (1-Real.log (y i))*decay m (L i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((show Tendsto _ _ _ from decay_fast h.pos).comp hL)
    filter_upwards [hk,(tendsto_nhdsWithin_iff.mp hy).1.eventually (gt_mem_nhds zero_lt_one)]
      with i hi hi'
    have hu := zero_lt_one.trans_le hi
    have hz : Real.log (y i) ≤ 0 := Real.log_nonpos (zout_pos hu _).le (le_of_lt hi')
    have hn : 0 < 1-Real.log (y i) := sub_pos.mpr (hz.trans_lt zero_lt_one)
    have hp : 0 < decay m (L i) := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos hn hp)]
    apply mul_le_mul_of_nonneg_right _ hp.le
    dsimp only [y]
    rw [zout,Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith [Real.log_nonneg hi]
  have hs {f : ℝ → Jet} {c : ℝ} (hf : SmallZero f c) :
      First l (fun i => decay m (L i)) (fun i => f (y i)) c := by
    refine ⟨hf.rate.comp hy,?_⟩
    simpa only [mul_comm] using first_raw hf hy ht
  have he : EndData l (fun i => decay m (L i)) (fun i => (b (y i)).zero)
      (fun i => window true m (decay m (L i)) (b (y i)).trans) 0 (-(leading m*a)) := by
    refine ⟨(decay_zero h.pos).comp hL,hs h.scalar.smallJ,hs h.scalar.smallY,?_,?_⟩
    · simpa only [zero_mul] using! second_raw h h.scalar.smallJm hk hy ha
    · simpa only [neg_mul] using! second_raw h h.scalar.smallYm hk hy ha
  rw [outAt,←reduced_out]
  refine (edge_matrix_limit true m he).congr' ?_
  filter_upwards [hk] with i hi
  exact congrArg columns (funext
    (endpoint_edge true m (decay m (L i)) (h.scalar.valid _ (zout_pos (zero_lt_one.trans_le hi) _)))).symm

end Transition.Joint
