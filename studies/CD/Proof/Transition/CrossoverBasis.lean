module
public import Transition.CrossoverRatio
public import Transition.Scattering

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter Set Wall
open scoped Matrix Real Topology

/-! The scalar estimates required by the low-x matrix limit hold for
the normalized oscillator frames constructed in Transition.Scattering.
The initial existence statement does not assume special functions. -/

variable {m C : ℝ} {b : ℝ → Frame}

lemma from_time {f : ℝ → ℝ} {a : ℝ}
    (h : Tendsto (fun t => f (Real.exp (-t))) atTop (𝓝 a)) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have ht : Tendsto (fun z : ℝ => -Real.log z) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  refine (h.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply,neg_neg,Real.exp_log (show 0 < z from hz)]

lemma exp_rpow (m t : ℝ) : Real.exp (-t)^m = decay m t := by
  rw [←Real.exp_mul]
  simp [decay,mul_comm]

/-- Wronskians and the order-zero and transverse oscillator equations
upgrade the fixed-frequency scalar assumptions to all low-x limits. -/
theorem near_of_basis (hm : 0 < m) (hC : C ≠ 0) (k : ℝ)
    (hb : ScalarInputs m C b)
    (hf : ∀ t, FrameAt m (waveNumber 1) (fun s => b (waveNumber 1 s)) t) :
    ∃ B, Near m C k B b := by
  have ha : Outgoing m C (fun t => b (Real.exp (-t))) := by
    simpa only [zout,one_mul,Real.one_rpow,div_one] using hb.outgoing zero_lt_one
  rw [show waveNumber 1 = (fun t => Real.exp (-t)) by funext t; simp [waveNumber]] at hf
  obtain ⟨B,hJ,hJlog,hH,hHd⟩ :=
    zero_asymptotes (p := fun t => (b (Real.exp (-t))).zero) k ha.J ha.Y
      (fun t => (hf t).zeroJ) (fun t => (hf t).zeroY) (fun t => (ha.valid t).1)
  obtain ⟨hj,hjd⟩ :=
    regular_limit (p := fun t => (b (Real.exp (-t))).trans) hm hC ha.Jm ha.Ym
      (fun t => (hf t).transJ.1) (fun t => (hf t).transY.1) (fun t => (ha.valid t).2)
  refine ⟨B,hb.valid,from_time hJ,hb.smallJ.rate,?_,?_,?_,?_,?_,hb.smallYm.val,?_,?_⟩
  · apply from_time
    simpa only [Real.log_exp] using hJlog
  · apply from_time
    simpa only [localPair,phase,Real.log_exp,mul_neg,sub_neg_eq_add] using hH
  · apply from_time
    simpa only [localPair,phase,Real.log_exp,mul_neg,sub_neg_eq_add] using hHd
  · apply from_time
    simpa only [jAt,exp_rpow] using hj
  · apply from_time
    simpa only [jAt,exp_rpow] using hjd
  · apply from_time
    simpa only [yAt,exp_rpow] using! ha.Ym.rate.zero
  · apply from_time
    simpa only [yAt,exp_rpow,Real.log_exp,neg_mul,neg_zero] using! (weighted_zero ha.Ym.rate).neg

/-- There is a single normalized real oscillator basis simultaneously
valid for every positive frequency, every common phase constant, and
every qualifying low-x window. -/
theorem low_x_basis (hm : 0 < m) :
    ∃ b : ℝ → Frame, ScalarInputs m (leading m) b ∧
      (∀ κ, 0 < κ → ∀ t, FrameAt m (waveNumber κ) (fun s => b (waveNumber κ s)) t) ∧
      ∀ (k : ℝ) (α : Type) (l : Filter α) (κ L R : α → ℝ), Windows l m κ L R →
        Tendsto (fun t => scaled m (κ t) (phase k (zin (κ t) (L t))) (L t) (R t) b) l
          (𝓝 (columns (low m (leading m)))) := by
  obtain ⟨b,hb,hf⟩ := Normalization.scalar_basis hm
  refine ⟨b,hb,hf,?_⟩
  intro k α l κ L R hw
  have hc := (Normalization.leading_positive hm).ne'
  obtain ⟨_,h⟩ := near_of_basis hm hc k hb (hf 1 zero_lt_one)
  exact low_x_matrix hm hc h hw

/-- For fixed x > 0, the incoming argument stays exactly x when
κ = x exp(-L). The endpoint itself converges to the symplectic
horizon map, even without assumptions on the frame away from x. -/
theorem horizon_incoming {x : ℝ} (hm : 0 < m) (hx : 0 < x)
    (k : ℝ) (hb : (b x).valid) :
    Tendsto (fun L => minus m (x*Real.exp (-L)) (phase k x) L b) atTop
      (𝓝 (columns (horizon m (localPair k b x) (jAt m b x)))) := by
  let p := localPair k b x
  let j := jAt m b x
  let y := yAt m b x
  let M := fun h => columns (edge false m h p (inPair m h j y))
  have hd : Continuous d := by
    exact (continuous_const.add (continuous_id.pow 2)).inv₀ (fun h => by dsimp; positivity)
  have ht : Continuous th := (continuous_const.sub (continuous_id.pow 2)).mul hd
  have hc : Continuous M := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro a
    fin_cases i <;>
      simp [M,columns,edge,crossU,crossV,offset,inPair,Pair.eval] <;> fun_prop
  rw [←eq9 m _ _ y]
  refine ((hc.tendsto 0).comp (decay_zero hm)).congr' (.of_forall fun L => ?_)
  have hz : zin (x*Real.exp (-L)) L = x := by
    rw [zin,mul_assoc,←Real.exp_add]
    simp
  have he := minus_edge m k L (mul_pos hx (Real.exp_pos (-L)))
    (show (b (zin (x*Real.exp (-L)) L)).valid by rw [hz]; exact hb)
  rw [hz] at he
  exact he.symm

/-- The two asymptotic scattering maps differ on the regular
transverse input column for every positive order. -/
theorem low_ne_outgoing (m C : ℝ) : columns (low m C) ≠ columns (outgoing m C) := by
  intro he
  have h := congrArg (fun M : Shear.Mat => M 2 2) he
  simp [columns,low,outgoing,shear,basis] at h

end Transition.Crossover
