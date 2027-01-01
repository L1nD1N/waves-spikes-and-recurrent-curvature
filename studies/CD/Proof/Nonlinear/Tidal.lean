module

public import Nonlinear.TidalBase

/-! The derivative entry of the curvature jet is the derivative of the
actual transformed field along the areal spatial line. The limit statement
retains the phase derivative, which need not vanish for drifting observers. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open BianchiZero BianchiAttractor Filter Transition.Tilt Ehlers
open scoped Topology

theorem transformedJet_space (x : Bianchi32.Data) (ε t ξ : ℝ) :
    HasDerivAt (fun r => (spaceLine (fun p => transfer ε (seedProfile x p))
      (seedGroupPoint x t ξ) r).U) (transformedJet x ε t ξ).2.2 0 := by
  have j := seed_space_jet x t (ξ + seedPhase x t)
  have he := (j.transform ε (by
    rw [spaceLine_zero, seedProfile_point]
    exact seedFields_pos _ _ _)).du
  rw [spaceLine_zero, ← seedGroupPoint, seedProfile_group_z, seedProfile_group_U] at he
  exact he

private theorem tidal_U_continuous {q : State} (hΔ : (Repeated.vi q).delta ≠ 0) :
    ContinuousAt (fun y => (Repeated.vi y).U) q := by
  refine continuousAt_pi.mpr fun i => ?_
  change ContinuousAt (fun y => 2 * (Repeated.vi y).num i / (Repeated.vi y).delta) q
  refine ContinuousAt.div ?_ ?_ hΔ
  · fin_cases i <;> simp [VI.num, Repeated.vi] <;> fun_prop
  · simp only [VI.delta, Repeated.vi]
    fun_prop

private theorem tidal_spin :
    Continuous (fun p : ℂ × Transition.Tilt.Vec ℝ => spin p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [spin, Ehlers.V, Ehlers.T] <;> fun_prop

private theorem tidal_turn :
    Continuous (fun p : ℂ × Transition.Tilt.Vec ℝ => turn p.1 (Ehlers.T p.2)) := by
  simp only [turn, Ehlers.T, Complex.mk_eq_add_mul_I]
  fun_prop

private theorem tidal_F :
    Continuous (fun p : Transition.Tilt.Vec ℝ × ℝ => F p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [F] <;> fun_prop

private theorem tidal_unmix (v : Transition.Tilt.Vec ℝ) :
    ContinuousAt (fun p : ℝ × Transition.Tilt.Vec ℝ => unmix p.1 p.2) (0,v) := by
  have hJ : Continuous (J : Transition.Tilt.Vec ℝ → Transition.Tilt.Vec ℝ) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [J] <;> fun_prop
  unfold unmix Transition.Tilt.mix
  fun_prop (disch := norm_num)

variable {α : Type*} {l : Filter α} {t ξ : α → ℝ} {L : ℝ}
variable (x : Bianchi32.Data)

private theorem tidal_scalars {q : State}
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q))
    (ha : q 5 = 0) (hr : q 2 = 0) (hd : 0 < 2 - q 1) :
    Tendsto (fun i => (seedBase x (t i)).c) l (𝓝 0) ∧
    Tendsto (fun i => (seedBase x (t i)).N) l (𝓝 0) := by
  have hi := tendsto_pi_nhds.mp ho
  have hd' := (hi 1).const_sub 2
  have hΔ : (2 - q 1)^2 - (q 5)^2 ≠ 0 := by
    simpa [ha] using pow_ne_zero 2 hd.ne'
  constructor
  · have hc := (hi 5).div hd' hd.ne'
    rw [ha, zero_div] at hc
    exact hc
  · have hn := (((hi 2).pow 2).const_mul 12).div ((hd'.pow 2).sub ((hi 5).pow 2)) hΔ
    rw [hr, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at hn
    exact hn

private theorem tidal_space {u : Transition.Tilt.Vec ℝ}
    (hu : Tendsto (fun i => (seedBase x (t i)).U) l (𝓝 u))
    (hc : Tendsto (fun i => (seedBase x (t i)).c) l (𝓝 0))
    (hn : Tendsto (fun i => (seedBase x (t i)).N) l (𝓝 0)) :
    Tendsto (fun i => (-(seedBase x (t i)).c) • (seedBase x (t i)).B) l (𝓝 0) := by
  have he : Tendsto (fun i => (seedBase x (t i)).e) l (𝓝 0) := by
    simpa only [seedBase_e] using hc
  have hf := tidal_F.continuousAt.tendsto.comp (hu.prodMk_nhds hn)
  have hb := (tidal_unmix (F u 0)).tendsto.comp (he.prodMk_nhds hf)
  simpa only [Function.comp_def, neg_zero, zero_smul, Base.B] using hc.neg.smul hb

theorem transformedJet_limit (ε : ℝ) {q : State} {h : ℂ}
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q))
    (ha : q 5 = 0) (hr : q 2 = 0) (hd : 0 < 2 - q 1)
    (hp : Tendsto (fun i => phase ε (seedGroupZ x (t i) (ξ i))) l (𝓝 h)) :
    Tendsto (fun i => transformedJet x ε (t i) (ξ i)) l (𝓝 (limitJet q h)) := by
  have hΔ : (Repeated.vi q).delta ≠ 0 := by
    simpa [Repeated.vi, VI.delta, ha] using pow_ne_zero 2 hd.ne'
  have hu : Tendsto (fun i => (seedBase x (t i)).U) l (𝓝 (Repeated.vi q).U) :=
    (tidal_U_continuous hΔ).tendsto.comp ho
  obtain ⟨hc, hn⟩ := tidal_scalars x ho ha hr hd
  have hs := tidal_space x hu hc hn
  have ht := tidal_turn.continuousAt.tendsto.comp (hp.prodMk_nhds hu)
  have hv := tidal_spin.continuousAt.tendsto.comp (hp.prodMk_nhds hu)
  have hw := (tidal_spin.continuousAt.tendsto.comp (ht.prodMk_nhds hu)).add
    (tidal_spin.continuousAt.tendsto.comp (hp.prodMk_nhds hs))
  simpa only [Function.comp_def, transformedJet, limitJet, reading_eq, spinRate,
    Real.sqrt_zero, neg_zero] using hv.prodMk_nhds (hn.sqrt.neg.prodMk_nhds hw)

private theorem tidal_phase (ε : ℝ)
    (hw : Tendsto (fun i => seedTwist x (t i)) l (𝓝 0))
    (hh : Tendsto (fun i => seedHeight x (t i)) l (𝓝 0))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => phase ε (seedGroupZ x (t i) (ξ i))) l (𝓝 1) := by
  have hc : ContinuousAt (phase ε) 0 := by
    unfold phase den
    fun_prop (disch := simp)
  have hp : Tendsto (phase ε) (𝓝 0) (𝓝 1) := by
    simpa [phase, den] using hc.tendsto
  exact hp.comp (seedGroupZ_zero x hw hh hξ)

theorem transformedJet_returns (ε : ℝ) {T : ℕ → ℝ} {q q' : State}
    (hret : Repeated.Returns x.val T q)
    (ht : Tendsto t l atTop)
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q'))
    (hd : 0 < 2 - q' 1) (ha : q' 5 = 0) (hr : q' 2 = 0)
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => transformedJet x ε (t i) (ξ i)) l (𝓝 (limitJet q' 1)) := by
  obtain ⟨hw, hh⟩ := seed_limits x (returns_Sclock x hret)
  exact transformedJet_limit x ε ho ha hr hd (tidal_phase x ε (hw.comp ht) (hh.comp ht) hξ)

theorem transformedJet_sharp (ε : ℝ)
    (ho : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp))
    (ht : Tendsto t l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => transformedJet x ε (t i) (ξ i)) l (𝓝 (limitJet Trap.sharp 1)) := by
  obtain ⟨hw, hh⟩ := sharp_seed_limits x ho
  have hd : 0 < 2 - Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact transformedJet_limit x ε (ho.comp ht) (by simp [Trap.sharp]) (by simp [Trap.sharp])
    hd (tidal_phase x ε (hw.comp ht) (hh.comp ht) hξ)

end Nonlinear
