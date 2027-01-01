module

public import Repeated.Orbit
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

noncomputable section

namespace Repeated

open Transition.Tilt BianchiZero BianchiPast BianchiAttractor

/-! Continuity of the evolution generator through vanishing observation pivots. -/

variable {z : State}

private theorem cont_U (hΔ : (vi z).delta ≠ 0) :
    ContinuousAt (fun y => (bg y).U) z := by
  apply continuousAt_pi.mpr
  intro i
  change ContinuousAt (fun y => ((2 * (vi y).num i / (vi y).delta : ℝ) : ℂ)) z
  apply Complex.continuous_ofReal.continuousAt.comp
  refine ContinuousAt.div ?_ ?_ ?_
  · fin_cases i <;> simp [VI.num, vi] <;> fun_prop
  · simp only [VI.delta, vi]
    fun_prop
  · exact hΔ

private theorem cont_c (hd : (vi z).d ≠ 0) :
    ContinuousAt (fun y => (bg y).c) z := by
  change ContinuousAt (fun y => (((vi y).a / (vi y).d : ℝ) : ℂ)) z
  apply Complex.continuous_ofReal.continuousAt.comp
  refine ContinuousAt.div ?_ ?_ ?_
  · exact (continuous_apply 5).continuousAt
  · exact continuousAt_const.sub (continuous_apply 1).continuousAt
  · exact hd

private theorem cont_e (hd : (vi z).d ≠ 0) :
    ContinuousAt (fun y => (bg y).e) z :=
  (continuousAt_const (y := ((1 : ℝ) : ℂ))).mul (cont_c hd)

private theorem cont_N (hΔ : (vi z).delta ≠ 0) :
    ContinuousAt (fun y => (bg y).N) z := by
  change ContinuousAt (fun y => ((12 * (vi y).r ^ 2 / (vi y).delta : ℝ) : ℂ)) z
  apply Complex.continuous_ofReal.continuousAt.comp
  refine ContinuousAt.div ?_ ?_ ?_
  · exact continuousAt_const.mul ((continuous_apply 2).continuousAt.pow 2)
  · simp only [vi, VI.delta]; fun_prop
  · exact hΔ

private theorem cont_dot :
    Continuous (fun p : Wave × Wave => dot p.1 p.2) := by
  unfold dot
  fun_prop

theorem regular_continuous (hd : (vi z).d ≠ 0) (hΔ : (vi z).delta ≠ 0) :
    ContinuousAt (fun y => (bg y).U 3 + (bg y).e * (bg y).U 1) z ∧
    ContinuousAt (fun y => rate (bg y)) z := by
  have hU := cont_U hΔ
  have hu := continuousAt_pi.mp hU
  have hm := cont_dot.continuousAt.comp (hU.prodMk_nhds hU)
  exact ⟨(hu 3).add ((cont_e hd).mul (hu 1)),
    (continuousAt_const.add (hu 0)).sub (continuousAt_const.mul
      ((continuousAt_const.sub (hm.div_const 4)).add ((cont_N hΔ).div_const 4)))⟩

private theorem cont_J : Continuous (J : Wave → Wave) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [J] <;> fun_prop

private theorem cont_F : Continuous (fun p : Wave × ℂ => F p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

private theorem cont_Fu (v : Wave) : Continuous (fun p : Wave × ℂ => Fu p.1 p.2 v) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [Fu] <;> fun_prop

private theorem cont_unmix {ε : State → ℂ} {U : State → Wave}
    (hc : ContinuousAt ε z) (he : 1 - ε z ^ 2 ≠ 0) (hu : ContinuousAt U z) :
    ContinuousAt (fun y => unmix (ε y) (U y)) z :=
  ((continuousAt_const.sub (hc.pow 2)).inv₀ he).smul
    (hu.add (hc.neg.smul (cont_J.continuousAt.comp hu)))

private theorem cont_reduced (hz : Interior (vi z)) {k : ℝ} (hk : k ≠ 0) (v : Wave) :
    ContinuousAt (fun y => (bg y).reduced (freq k) v) z := by
  have hu := cont_U hz.delta.ne'
  have hn := cont_N hz.delta.ne'
  have hc := cont_c hz.d.ne'
  have hε := cont_e hz.d.ne'
  have he : 1 - (bg z).e ^ 2 ≠ 0 := (tilt (vi z)).toComplex_tilt hz.e
  have hh : ContinuousAt (fun y => (bg y).h) z := continuousAt_const
  have hm := cont_F.continuousAt.comp (hu.prodMk_nhds hn)
  have hf := (cont_Fu v).continuousAt.comp (hu.prodMk_nhds hn)
  have hD : ContinuousAt (fun y => (bg y).denom (freq k)) z :=
    continuousAt_const.add (hh.mul ((hn.div_const 2).sub continuousAt_const))
  have hC : ContinuousAt (fun y => (bg y).coeff (freq k)) z :=
    (hc.mul continuousAt_const).sub ((hε.mul hn).div_const 2)
  have hread : ContinuousAt (fun y => (bg y).read (freq k) v) z := by
    have hmix : ContinuousAt (fun y => mix (bg y).e v) z :=
      continuousAt_const.add (hε.smul continuousAt_const)
    exact (cont_dot.continuousAt.comp
      (hu.prodMk_nhds (cont_J.continuousAt.comp hmix))).neg.div
      (continuousAt_const.mul hC)
      (mul_ne_zero two_ne_zero ((tilt (vi z)).coeff_ne k hk hz.c))
  exact (cont_unmix hε he ((continuousAt_const.mul hc).smul continuousAt_const)).add
    ((cont_unmix hε he hf).add ((hn.mul hread).smul ((cont_unmix hε he hu).sub
      ((hh.div hD ((tilt (vi z)).denom_ne k hk)).smul (cont_unmix hε he hm)))))

private theorem cont_system (hz : Interior (vi z)) {k : ℝ} (hk : k ≠ 0) :
    ContinuousAt (system k) z := by
  have hp : ContinuousAt (fun y => (pace (vi y) : ℂ)) z := by
    apply Complex.continuous_ofReal.continuousAt.comp
    unfold pace
    refine ContinuousAt.div ?_ ?_ ?_
    · simp only [vi, VI.delta]; fun_prop
    · exact continuousAt_const.sub (continuous_apply 1).continuousAt
    · exact hz.d.ne'
  have he : 1 - (bg z).e ^ 2 ≠ 0 := (tilt (vi z)).toComplex_tilt hz.e
  have hs := (cont_e hz.d.ne').pow 2
  have hphase : ContinuousAt (fun y => freq k * (bg y).e ^ 2 / (1 - (bg y).e ^ 2)) z :=
    (continuousAt_const.mul hs).div (continuousAt_const.sub hs) he
  apply hp.smul
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact (continuousAt_pi.mp (cont_reduced hz hk (Pi.single j 1)) i).add
    (hphase.mul continuousAt_const)

theorem evolution_continuous {x : Data} (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0) :
    Continuous (evolution x k) := by
  exact continuous_iff_continuousAt.mpr fun t =>
    (cont_system (interior hx t) hk).comp (orbit_path x).cont.continuousAt

end Repeated
