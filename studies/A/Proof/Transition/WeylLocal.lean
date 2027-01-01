module
public import Transition.Weyl
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl
open Real Filter
open scoped Topology

/-! # A local derivative on asymmetric windows

Write L for the outgoing time and κ = exp(-10L). Then u = exp(-L/2)
satisfies u⁵ = κ^(1/4). The signed local derivative includes the factor z
from the proper wavenumber and the inverse curvature clock speed.
-/

def longFreq (L : ℝ) := exp (-(10*L))
def start (L : ℝ) := log (2*longFreq L)
def endRate (u : ℝ) := clockRate (speed (3/2) (cutT u)) ((3/2*cutS u)^2) (3/2) (cutT u)

def gradient (s : Degree) (κ t : ℝ) :=
  Wall.waveNumber κ t * measured s κ t /
    clockRate (speed (3/2) (Wall.taubT (3/2) t)) ((3/2*Wall.taubS (3/2) t)^2)
      (3/2) (Wall.taubT (3/2) t)

def localExt (s : Degree) (u : ℝ) :=
  regular s (cutT u) (cutS u) (u^22) (u^38 * (1+u^6)/2)

theorem localExt_zero (s : Degree) :
    localExt s 0 = -factor (3/2) * slope s (1-3/2) := by
  rw [← exitExt_zero]
  norm_num [localExt,exitExt,cutZ,outgoingR]

theorem localExt_continuous (s : Degree) : ContinuousAt (localExt s) 0 := by
  unfold localExt
  apply regular_continuous
  · unfold cutT
    fun_prop (disch := norm_num)
  · unfold cutS
    fun_prop (disch := norm_num)
  · fun_prop
  · fun_prop
  · norm_num [cutS]
  · norm_num [cutT,speed]
  · norm_num [cutT,speed]

theorem endRate_zero : endRate 0 = 13/4 := by
  norm_num [endRate,cutS,cutT,clockRate_zero,speed,base]

theorem endRate_continuous : ContinuousAt endRate 0 := by
  have hf : F (speed (3/2) (cutT 0)) ((3/2*cutS 0)^2) ≠ 0 := by
    norm_num [cutS,cutT,speed,F_zero,flatFactor,base]
  have ht : ContinuousAt cutT 0 := by unfold cutT; fun_prop (disch := norm_num)
  have hs : ContinuousAt cutS 0 := by unfold cutS; fun_prop (disch := norm_num)
  have ha : ContinuousAt (fun u => speed (3/2) (cutT u)) 0 := by
    unfold speed
    fun_prop
  unfold endRate clockRate
  apply continuousAt_dClock
  · exact ha
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · exact hf

theorem output_scaled (s : Degree) {u : ℝ} (hu : 0 < u) :
    u^5 * (u^22 * transverse s (cutT u) (cutS u) (u^22) / endRate u) =
      3 * localExt s u / ((1+u^6) * endRate u) := by
  have he : transverse s (cutT u) (cutS u) (u^22) =
      (3/2*cutS u*(1/u^30)) * localExt s u := by
    unfold localExt
    apply transverse_regular
    · exact cut_unit u
    · unfold cutS
      positivity
    · positivity
    · positivity
    · have h : √(u^22) = u^11 := by
        rw [show u^22 = (u^11)^2 by ring,Real.sqrt_sq (by positivity)]
      rw [h,cutT,cutS]
      field_simp
      ring
    · unfold cutS cutT
      field_simp
      ring
  rw [he, cutS]
  field_simp

theorem long_frequency (L : ℝ) :
    longFreq L = parameter L ^ 20 ∧
    Wall.waveNumber (longFreq L) L = parameter L ^ 22 ∧
    Wall.waveNumber (longFreq L) (start L) = 1/2 := by
  have hp : 0 < longFreq L := exp_pos _
  refine ⟨?_,?_,?_⟩
  · rw [longFreq,parameter,← exp_nat_mul]
    congr 1
    norm_num
    ring
  · rw [Wall.waveNumber,longFreq,parameter,← exp_nat_mul,← exp_add]
    congr 1
    norm_num
    ring
  · rw [Wall.waveNumber,start,exp_neg,exp_log (by positivity)]
    field_simp

theorem scaled_gradient (s : Degree) (L : ℝ) :
    parameter L ^ 5 * gradient s (longFreq L) L =
      3 * localExt s (parameter L) / ((1+parameter L ^ 6) * endRate (parameter L)) := by
  rw [gradient,measured_eq,time_T,time_S,(long_frequency L).2.1]
  exact output_scaled s (parameter_pos L)

theorem scaled_gradient_limit (s : Degree) :
    Tendsto (fun L => parameter L ^ 5 * gradient s (longFreq L) L)
      atTop (𝓝 (3*(-factor (3/2)*slope s (1-3/2))/(13/4))) := by
  let f := fun u => 3 * localExt s u / ((1+u^6)*endRate u)
  have hc : ContinuousAt f 0 := by
    have := localExt_continuous s
    have := endRate_continuous
    unfold f
    fun_prop (disch := norm_num [endRate_zero])
  have he : f 0 = 3*(-factor (3/2)*slope s (1-3/2))/(13/4) := by
    simp [f,localExt_zero,endRate_zero]
  rw [← he]
  exact (hc.tendsto.comp (tendsto_nhdsWithin_iff.mp parameter_limit).1).congr
    (fun L => (scaled_gradient s L).symm)

theorem gradient_limit :
    Tendsto (fun L => parameter L ^ 5 * gradient .quad (longFreq L) L)
      atTop (𝓝 (-(2960/2197))) := by
  convert scaled_gradient_limit .quad using 2
  norm_num [factor,base,slope]

theorem gradient_growth :
    Tendsto (fun L => |gradient .quad (longFreq L) L|) atTop atTop := by
  have ht : Tendsto (fun L => parameter L ^ 5) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun L => ?_)⟩
    · simpa using ((tendsto_nhdsWithin_iff.mp parameter_limit).1.pow 5)
    · exact pow_pos (parameter_pos L) _
  apply ((tendsto_inv_nhdsGT_zero.comp ht).atTop_mul_pos (by norm_num)
    gradient_limit.abs).congr
  intro L
  simp only [Function.comp_apply, abs_mul, abs_of_pos (pow_pos (parameter_pos L) 5)]
  exact inv_mul_cancel_left₀ (pow_pos (parameter_pos L) 5).ne' _

def inputBound := 3 * |Crest.V (1/2)| + 2 * |Crest.Vdot (1/2)|

theorem input_bound (L : ℝ) : ‖Wave.data (longFreq L) (start L)‖ ≤ inputBound := by
  let T := Wall.taubT (3/2) (start L)
  let S := Wall.taubS (3/2) (start L)
  have hu : S^2 + T^2 = 1 := Wall.taub_unit _ _
  have hs : |S| ≤ 1 := by nlinarith [sq_abs S,sq_nonneg T]
  have ht : |T| ≤ 1 := by nlinarith [sq_abs T,sq_nonneg S]
  let V := Crest.V (1/2)
  let W := Crest.Vdot (1/2)
  have h0 := abs_nonneg V
  have h1 := abs_nonneg W
  have hf : 0 ≤ inputBound := by unfold inputBound; positivity
  have H (a b : ℝ) (ha : |a| ≤ 1) : |a*b| ≤ |b| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg b)
  rw [Wave.data,Wave.seed,(long_frequency L).2.2,pi_norm_le_iff_of_nonneg hf]
  intro i
  change |Wall.toWall (3/2) T S (1/2) ![0,0,V,W] i| ≤ 3*|V|+2*|W|
  fin_cases i <;> simp [Wall.toWall_eq, Wall.beta, Wall.numerator]
  · linarith [mul_le_mul_of_nonneg_right hs h0]
  · have hs' : |S * (T * V)| ≤ |V| := (H _ _ hs).trans (H _ _ ht)
    rw [mul_assoc (3/2:ℝ)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul (3/2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
    linarith [H S W hs]
  · have hh := abs_sub (3/2*V) (T*W)
    rw [abs_mul (3/2:ℝ),abs_of_pos (by norm_num : (0:ℝ) < 3/2)] at hh
    linarith [H T W ht]
  · linarith [mul_le_mul_of_nonneg_right ht h0]

theorem input_lower (L : ℝ) : 1/3 ≤ ‖Wave.data (longFreq L) (start L)‖ := by
  let T := Wall.taubT (3/2) (start L)
  let S := Wall.taubS (3/2) (start L)
  have hu : S^2 + T^2 = 1 := Wall.taub_unit _ _
  let V := Crest.V (1/2)
  have hv : 1 < V := by
    obtain ⟨hc,_,hs,_⟩ := half_trig
    dsimp [V,Crest.V]
    rw [lt_div_iff₀ (by positivity)]
    have hr : √(1/2) < 1 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  let y := Wave.data (longFreq L) (start L)
  have he : (y 0)^2 + (2*y 3)^2 = V^2 := by
    dsimp only [y,Wave.data,Wave.seed]
    rw [(long_frequency L).2.2]
    simp [Wall.toWall_eq,Wall.beta,Wall.numerator]
    dsimp [T,S,V] at *
    rw [← one_div (2:ℝ)]
    linear_combination Crest.V (1/2)^2 * hu
  by_contra! h
  have hh := (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)).mp h.le
  have h₀ : |y 0| ≤ 1/3 := hh 0
  have h₃ : |y 3| ≤ 1/3 := hh 3
  nlinarith only [hv,he,h₀,h₃,sq_abs (y 0),sq_abs (y 3),
    abs_nonneg (y 0),abs_nonneg (y 3)]

theorem regular_window :
    ∀ᶠ L in atTop, RegularAt (start L) ∧ RegularAt L := by
  have hs : Tendsto (fun L => -start L) atTop atTop := by
    have h : Tendsto (fun L : ℝ => 10*L + -log 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _
        (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 10))
    apply h.congr
    intro L
    rw [start,longFreq,log_mul (by norm_num) (exp_pos _).ne',log_exp]
    ring
  have hr := (tendsto_nhdsWithin_iff.mp parameter_limit).1.eventually regular_cuts
  filter_upwards [hs.eventually hr,hr] with L hi ho
  constructor
  · have hh : RegularAt (- -start L) := by
      rw [RegularAt,time_T_neg,time_S_neg]
      exact hi.1
    rwa [neg_neg] at hh
  · rw [RegularAt,time_T,time_S]
    exact ho.2

/-- The order-two local gradient grows on asymmetric windows, on an exact
wall solution with bounded incoming (p,p',w,ρ). The exponent is one quarter
of the inverse frequency. -/
theorem one_pass_local :
    (∀ L, 1/3 ≤ ‖Wave.data (longFreq L) (start L)‖ ∧
       ‖Wave.data (longFreq L) (start L)‖ ≤ inputBound ∧
       ∀ t, Wall.WallAt (3/2) (Wall.taubT (3/2)) (Wall.taubS (3/2))
         (Wall.waveNumber (longFreq L)) (Wave.data (longFreq L)) t) ∧
    (∀ᶠ L in atTop, RegularAt (start L) ∧ RegularAt L) ∧
    Tendsto (fun L => parameter L ^ 5 * gradient .quad (longFreq L) L)
      atTop (𝓝 (-(2960/2197))) ∧
    Tendsto (fun L => |gradient .quad (longFreq L) L|) atTop atTop :=
  ⟨fun L => ⟨input_lower L, input_bound L, data_solves (exp_pos _)⟩,
    regular_window,gradient_limit,gradient_growth⟩

end Transition.Weyl

