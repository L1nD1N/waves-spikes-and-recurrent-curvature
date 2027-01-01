module

public import Nonlinear.Seed
public import Nonlinear.Kasner
import Bianchi32.OccClock

/-! The transformed four-vector inherits every regular orbit limit.
The observation points may move anywhere on a fixed spatial half-line.
The clock argument and the direct Kasner endpoint argument are separate. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter Transition.Tilt Ehlers
open scoped Topology

def reading (x : Bianchi32.Data) (ε t ξ : ℝ) : Transition.Tilt.Vec ℝ :=
  (Ehlers.transfer ε (seedProfile x (seedGroupPoint x t ξ))).U

theorem reading_eq (x : Bianchi32.Data) (ε t ξ : ℝ) :
    reading x ε t ξ = Ehlers.spin (Ehlers.phase ε (seedGroupZ x t ξ)) (seedBase x t).U := by
  simp [reading, Ehlers.transfer]

theorem returns_Sclock (x : Bianchi32.Data) {T : ℕ → ℝ} {q : State}
    (hr : Repeated.Returns x.val T q) : Tendsto (Sclock x) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨j,hj⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (T j)] with t ht
  exact hj.trans ((hr.index j).trans (Occ.mono_S x ht))

private theorem reading_U_continuous {q : State} (hΔ : (Repeated.vi q).delta ≠ 0) :
    ContinuousAt (fun y => (Repeated.tilt (Repeated.vi y)).U) q := by
  refine continuousAt_pi.mpr fun i => ?_
  change ContinuousAt (fun y => 2 * (Repeated.vi y).num i / (Repeated.vi y).delta) q
  refine ContinuousAt.div ?_ ?_ hΔ
  · fin_cases i <;> simp [VI.num, Repeated.vi] <;> fun_prop
  · simp only [VI.delta, Repeated.vi]
    fun_prop

private theorem reading_spin_continuous :
    Continuous (fun p : ℂ × Transition.Tilt.Vec ℝ => Ehlers.spin p.1 p.2) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Ehlers.spin, Ehlers.V, Ehlers.T] <;> fun_prop

private theorem reading_spin_one (U : Transition.Tilt.Vec ℝ) : Ehlers.spin 1 U = U := by
  funext i
  fin_cases i <;> simp [Ehlers.spin, Ehlers.V, Ehlers.T]

private theorem reading_phase_zero (ε : ℝ) : Tendsto (Ehlers.phase ε) (𝓝 0) (𝓝 1) := by
  have hc : ContinuousAt (Ehlers.phase ε) 0 := by
    unfold Ehlers.phase Ehlers.den
    fun_prop (disch := simp)
  simpa [Ehlers.phase, Ehlers.den] using hc.tendsto

variable {α : Type*} {l : Filter α} {t ξ : α → ℝ} {L : ℝ}

private theorem weighted_zero {f : α → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => Real.exp (-4 * ξ i) * f i) l (𝓝 0) := by
  have hb : Tendsto (fun i => Real.exp (-4 * L) * ‖f i‖) l (𝓝 0) := by
    simpa using hf.norm.const_mul (Real.exp (-4 * L))
  apply squeeze_zero_norm' _ hb
  filter_upwards [hξ] with i hi
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)

variable (x : Bianchi32.Data)

theorem seedGroupZ_zero
    (hw : Tendsto (fun i => seedTwist x (t i)) l (𝓝 0))
    (hh : Tendsto (fun i => seedHeight x (t i)) l (𝓝 0))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => seedGroupZ x (t i) (ξ i)) l (𝓝 0) := by
  have hw' := Complex.continuous_ofReal.continuousAt.tendsto.comp (weighted_zero hw hξ)
  have hh' := Complex.continuous_ofReal.continuousAt.tendsto.comp (weighted_zero hh hξ)
  simpa only [seedGroupZ, Complex.mk_eq_add_mul_I, Function.comp_def, Complex.ofReal_zero,
    zero_mul, add_zero] using hw'.add (hh'.mul_const Complex.I)

theorem reading_limit (ε : ℝ) {q : State}
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q))
    (hΔ : (Repeated.vi q).delta ≠ 0)
    (hw : Tendsto (fun i => seedTwist x (t i)) l (𝓝 0))
    (hh : Tendsto (fun i => seedHeight x (t i)) l (𝓝 0))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => reading x ε (t i) (ξ i)) l (𝓝 (Repeated.tilt (Repeated.vi q)).U) := by
  have hp := (reading_phase_zero ε).comp (seedGroupZ_zero x hw hh hξ)
  have hu := (reading_U_continuous hΔ).tendsto.comp ho
  have hs := reading_spin_continuous.continuousAt.tendsto.comp (hp.prodMk_nhds hu)
  simp only [Function.comp_def, reading_spin_one] at hs
  simp only [reading_eq]
  exact hs

/-- Returns are needed only to make the clock unbounded. The orbit limit
may be sampled with a completely different index, time and spatial shift. -/
theorem reading_returns (ε : ℝ) {T : ℕ → ℝ} {q q' : State}
    (hr : Repeated.Returns x.val T q)
    (ht : Tendsto t l atTop)
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q'))
    (hd : 0 < 2 - q' 1) (ha : q' 5 = 0)
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => reading x ε (t i) (ξ i)) l (𝓝 (Repeated.tilt (Repeated.vi q')).U) := by
  obtain ⟨hw, hh⟩ := seed_limits x (returns_Sclock x hr)
  refine reading_limit x ε ho ?_ (hw.comp ht) (hh.comp ht) hξ
  simpa [Repeated.vi, VI.delta, ha] using pow_ne_zero 2 hd.ne'

/-- The sharp Kasner endpoint does not require recurrent visits. -/
theorem reading_sharp (ε : ℝ)
    (ho : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp))
    (ht : Tendsto t l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => reading x ε (t i) (ξ i)) l
      (𝓝 (Repeated.tilt (Repeated.vi Trap.sharp)).U) := by
  obtain ⟨hw, hh⟩ := sharp_seed_limits x ho
  refine reading_limit x ε (ho.comp ht) ?_ (hw.comp ht) (hh.comp ht) hξ
  have hd : 0 < 2 - Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simpa [Repeated.vi, VI.delta, Trap.sharp] using pow_ne_zero 2 hd.ne'

end Nonlinear
