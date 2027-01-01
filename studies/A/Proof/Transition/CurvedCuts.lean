module
public import Transition.CurvedBase
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Real Filter
open scoped Topology

/-! The reference wave has frequency κ = exp(-L)/2. Besides the
symmetric cuts -L,L the local observation is made at t = -log κ / 10.
The input wave number is exactly 1/2 for all L. -/

def mid (L : ℝ) : ℝ := (L+Real.log 2)/10

theorem mid_limit : Tendsto mid atTop atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (by norm_num)

theorem mid_freq (L : ℝ) : Weyl.longFreq (mid L) = Weyl.frequency L := by
  rw [Weyl.longFreq,show -(10*mid L) = -L-log 2 by unfold mid; ring,
    exp_sub,exp_log (by norm_num),Weyl.frequency]

theorem mid_start (L : ℝ) : Weyl.start (mid L) = -L := by
  rw [Weyl.start,mid_freq,Weyl.frequency,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    log_exp]

theorem mid_power (L : ℝ) :
    (Weyl.frequency L)^(1/4:ℝ) = Weyl.parameter (mid L)^5 := by
  rw [←mid_freq,Weyl.longFreq,Weyl.parameter,←exp_mul,←exp_nat_mul]
  congr 1
  norm_num
  ring

theorem gradient_limit :
    Tendsto (fun L => (Weyl.frequency L)^(1/4:ℝ) *
      Weyl.gradient .quad (Weyl.frequency L) (mid L)) atTop (𝓝 (-(2960/2197))) := by
  refine (Weyl.gradient_limit.comp mid_limit).congr (fun L => ?_)
  rw [Function.comp_apply,mid_freq,mid_power]

/-- Entry value of the signed contrast, before taking its ratio
with the output. The normalization is fixed by the transverse seed. -/
def entryValue (s : Weyl.Degree) : ℝ :=
  6 / √(1/2) * (Weyl.slope s (5/2) * Weyl.incoming s (1/2))

theorem entryValue_ne (s : Weyl.Degree) : entryValue s ≠ 0 := by
  rw [entryValue,←Weyl.entryExt_zero]
  exact mul_ne_zero (by positivity) (Weyl.entryExt_nonzero s)

/-- The powers of the vanishing cut parameter cancel before passing
to the limit. The remaining scalar factor is regular at zero. -/
theorem entry_limit (s : Weyl.Degree) :
    Tendsto (fun L => Weyl.measured s (Weyl.frequency L) (-L)) atTop (𝓝 (entryValue s)) := by
  let g := fun u : ℝ => 6 / ((1+u^6)*√(1/2)) * Weyl.entryExt s u
  have hc : ContinuousAt g 0 := by
    have := Weyl.entryExt_continuous s
    unfold g
    fun_prop (disch := positivity)
  have he : g 0 = entryValue s := by simp [g,entryValue,Weyl.entryExt_zero]
  rw [←he]
  refine (hc.tendsto.comp (tendsto_nhdsWithin_iff.mp Weyl.parameter_limit).1).congr ?_
  intro L
  have hp := Weyl.parameter_pos L
  rw [Function.comp_apply,Weyl.input_eq,Weyl.entry_eq s hp]
  unfold g Weyl.cutS Weyl.normFactor
  field_simp
  ring

private def entryRate (u : ℝ) :=
  Weyl.clockRate (Weyl.speed (3/2) (-Weyl.cutT u)) ((3/2*Weyl.cutS u)^2)
    (3/2) (-Weyl.cutT u)

private theorem entryRate_zero : entryRate 0 = 37/4 := by
  norm_num [entryRate,Weyl.cutS,Weyl.cutT,Weyl.clockRate_zero,Weyl.speed,Weyl.base]

private theorem entryRate_continuous : ContinuousAt entryRate 0 := by
  have hf : Weyl.F (Weyl.speed (3/2) (-Weyl.cutT 0)) ((3/2*Weyl.cutS 0)^2) ≠ 0 := by
    norm_num [Weyl.cutS,Weyl.cutT,Weyl.speed,Weyl.F_zero,Weyl.flatFactor,Weyl.base]
  have ht : ContinuousAt Weyl.cutT 0 := by unfold Weyl.cutT; fun_prop (disch := norm_num)
  have hs : ContinuousAt Weyl.cutS 0 := by unfold Weyl.cutS; fun_prop (disch := norm_num)
  have ha : ContinuousAt (fun u => Weyl.speed (3/2) (-Weyl.cutT u)) 0 := by
    unfold Weyl.speed
    fun_prop
  unfold entryRate Weyl.clockRate
  apply Weyl.continuousAt_dClock
  · exact ha
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · exact hf

theorem entry_gradient_limit (s : Weyl.Degree) :
    Tendsto (fun L => Weyl.gradient s (Weyl.frequency L) (-L)) atTop
      (𝓝 (2/37 * entryValue s)) := by
  have hr := entryRate_continuous.tendsto.comp
    (tendsto_nhdsWithin_iff.mp Weyl.parameter_limit).1
  rw [entryRate_zero] at hr
  have h := ((entry_limit s).const_mul (1/2:ℝ)).div hr (by norm_num)
  rw [show (1/2:ℝ)*entryValue s/(37/4) = 2/37*entryValue s by ring] at h
  refine h.congr (fun L => ?_)
  rw [Weyl.gradient,Weyl.input_frequency,Weyl.time_T_neg,Weyl.time_S_neg]
  rfl

theorem entry_gradient_ne (s : Weyl.Degree) : 2/37 * entryValue s ≠ 0 :=
  mul_ne_zero (by norm_num) (entryValue_ne s)

/-- All three reference cuts are regular for sufficiently large L,
and both possible input denominators are then nonzero. -/
theorem cuts :
    ∀ᶠ L in atTop, 0 ≤ L ∧ mid L ∈ Set.Icc (-L) L ∧
      Weyl.RegularAt (-L) ∧ Weyl.RegularAt L ∧ Weyl.RegularAt (mid L) ∧
      (∀ s : Weyl.Degree, Weyl.measured s (Weyl.frequency L) (-L) ≠ 0) := by
  have hn (s : Weyl.Degree) := (entry_limit s).eventually_ne (entryValue_ne s)
  filter_upwards [eventually_ge_atTop (log 2),Weyl.one_pass,
    mid_limit.eventually Weyl.regular_window,hn .quad,hn .cube] with L hl hw hm hq hc
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨hp.le.trans hl,?_,hw.2.2.1,hw.2.2.2.1,hm.2,?_⟩
  · unfold mid
    constructor <;> linarith
  · intro s
    cases s
    · exact hq
    · exact hc

end Transition.Curved
