module
public import Transition.ShearMatrix

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open Asymptotics
/-! Scalar Bessel inputs stated directly in the argument z, independently
of both the frequency κ and the interface prescription χ. The rates are
time derivatives, i.e. minus z times the ordinary argument derivatives. -/

structure Oscillatory (f : ℝ → Jet) : Prop where
  val : bounded (fun z => √z * (f z).val)
  rate : bounded (fun z => (f z).rate / √z)

structure SmallZero (f : ℝ → Jet) (a : ℝ) : Prop where
  val : (fun z => (f z).val / (1 - Real.log z)) =O[𝓝[>] (0:ℝ)] (fun _ => (1:ℝ))
  rate : Tendsto (fun z => (f z).rate) (𝓝[>] 0) (𝓝 a)

structure SmallTrans (m : ℝ) (f : ℝ → Jet) (a : ℝ) : Prop where
  val : Tendsto (fun z => z^m * (f z).val) (𝓝[>] 0) (𝓝 a)
  rate : Tendsto (fun z => (1 - Real.log z) * (z^m * ((f z).rate - m*(f z).val)))
    (𝓝[>] 0) (𝓝 0)

/-- Only four scalar jets and their Wronskians enter. No endpoint or
matrix asymptotics are part of the assumptions. The positive-order
normalization is specified by the constant C. -/
structure ScalarInputs (m C : ℝ) (b : ℝ → Frame) : Prop where
  valid : ∀ z, 0 < z → (b z).valid
  largeJ : Oscillatory (fun z => (b z).zero.J)
  largeY : Oscillatory (fun z => (b z).zero.Y)
  largeJm : Oscillatory (fun z => (b z).trans.J)
  largeYm : Oscillatory (fun z => (b z).trans.Y)
  smallJ : SmallZero (fun z => (b z).zero.J) 0
  smallY : SmallZero (fun z => (b z).zero.Y) wr
  smallJm : SmallTrans m (fun z => (b z).trans.J) 0
  smallYm : SmallTrans m (fun z => (b z).trans.Y) (-C)

variable {m C κ a : ℝ} {f : ℝ → Jet} {b : ℝ → Frame}

lemma zin_pos (hk : 0 < κ) (t : ℝ) : 0 < zin κ t := mul_pos hk (Real.exp_pos _)
lemma zout_pos (hk : 0 < κ) (t : ℝ) : 0 < zout κ t := mul_pos hk (Real.exp_pos _)

lemma zout_zero (hk : 0 < κ) : Tendsto (zout κ) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (zout_pos hk)⟩
  simpa only [mul_zero] using! Real.tendsto_exp_neg_atTop_nhds_zero.const_mul κ

lemma Oscillatory.large (hf : Oscillatory f) (hk : 0 < κ) :
    Large κ (fun t => f (zin κ t)) := by
  have ht : Tendsto (zin κ) atTop atTop := Real.tendsto_exp_atTop.const_mul_atTop hk
  exact ⟨IsBigO.comp_tendsto hf.val ht, IsBigO.comp_tendsto hf.rate ht⟩

lemma log_ratio (hk : 0 < κ) :
    Tendsto (fun t => (1-Real.log (zout κ t))/(1+t)) atTop (𝓝 1) := by
  have h := (reciprocal.const_mul (Real.log κ)).const_sub 1
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [zout,Real.log_mul hk.ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

lemma SmallZero.long (hf : SmallZero f a) (hk : 0 < κ) :
    Long (fun t => f (zout κ t)) a := by
  refine ⟨?_,hf.rate.comp (zout_zero hk)⟩
  have h₁ : bounded (fun t => (f (zout κ t)).val / (1-Real.log (zout κ t))) :=
    hf.val.comp_tendsto (zout_zero hk)
  have h₂ := h₁.mul ((log_ratio hk).isBigO_one ℝ)
  unfold bounded at h₂
  refine h₂.congr' ?_ (.refl _ _)
  filter_upwards [eventually_gt_atTop (Real.log κ)] with t ht
  have hn : 0 < 1-Real.log (zout κ t) := by
    rw [zout,Real.log_mul hk.ne' (Real.exp_pos _).ne',Real.log_exp]
    linarith
  rw [←mul_div_assoc,div_mul_cancel₀ _ hn.ne']

lemma zout_pow (hk : 0 < κ) (m t : ℝ) : (zout κ t)^m = κ^m * decay m t := by
  rw [zout,Real.mul_rpow hk.le (Real.exp_pos _).le,←Real.exp_mul]
  simp [decay,mul_comm]

lemma SmallTrans.trans (hf : SmallTrans m f a) (hk : 0 < κ) :
    Trans m (fun t => f (zout κ t)) (a / κ^m) := by
  have hp := Real.rpow_pos_of_pos hk m
  constructor
  · refine ((hf.val.comp (zout_zero hk)).div_const (κ^m)).congr' (.of_forall fun t => ?_)
    simp only [Function.comp_apply,zout_pow hk,X]
    field_simp
  · have h := ((hf.rate.comp (zout_zero hk)).div (log_ratio hk) one_ne_zero).div_const (κ^m)
    rw [zero_div,zero_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log κ),eventually_gt_atTop (0:ℝ)] with t ht ht'
    have hn : 0 < 1-Real.log (zout κ t) := by
      rw [zout,Real.log_mul hk.ne' (Real.exp_pos _).ne',Real.log_exp]
      linarith
    simp only [Pi.div_apply,Function.comp_apply,zout_pow hk,Xdot]
    field_simp

theorem ScalarInputs.incoming (h : ScalarInputs m C b) (hk : 0 < κ) :
    Incoming κ (fun t => b (zin κ t)) :=
  ⟨fun t => h.valid _ (zin_pos hk t),h.largeJ.large hk,h.largeY.large hk,
    h.largeJm.large hk,h.largeYm.large hk⟩

theorem ScalarInputs.outgoing (h : ScalarInputs m C b) (hk : 0 < κ) :
    Outgoing m (C / κ^m) (fun t => b (zout κ t)) :=
  ⟨fun t => h.valid _ (zout_pos hk t),h.smallJ.long hk,h.smallY.long hk,
    by simpa only [zero_div] using h.smallJm.trans hk,
    by simpa only [neg_div] using h.smallYm.trans hk⟩

end Transition.Shear
