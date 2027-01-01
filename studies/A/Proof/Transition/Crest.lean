module
public import Transition.WallBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Crest
open Filter Real
open scoped Topology

/-! Pure transverse modes, with the time derivative taken along z' = -z.
The scalar readout is the signed sine coefficient at the Taub crest. -/

def frequency (κ t : ℝ) : ℝ := κ * exp (-t)

theorem frequency_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : 0 < frequency κ t :=
  mul_pos hκ (exp_pos _)

theorem frequency_deriv (κ t : ℝ) :
    HasDerivAt (frequency κ) (-frequency κ t) t := by
  convert ((hasDerivAt_id' t).neg.exp.const_mul κ) using 1
  · rfl
  dsimp [frequency]
  ring

@[simp] theorem frequency_zero (κ : ℝ) : frequency κ 0 = κ := by
  simp [frequency]

theorem frequency_log {κ : ℝ} (hκ : 0 < κ) : frequency κ (log κ) = 1 := by
  rw [frequency, exp_neg, exp_log hκ, mul_inv_cancel₀ hκ.ne']

def readout (m z v vdot : ℝ) : ℝ := z * (vdot + m^2 * v / (2 + m^2/2))

def V (z : ℝ) : ℝ := (cos z + z * sin z) / (z * √z)
def Vdot (z : ℝ) : ℝ := 3/2 * V z - √z * cos z

def crest (κ : ℝ) : ℝ := readout (3/2) κ (V κ) (Vdot κ)

section Derivatives

variable {z : ℝ → ℝ} {t : ℝ} (hz : 0 < z t) (hd : HasDerivAt z (-z t) t)
include hz hd

private theorem sqrt_deriv : HasDerivAt (fun s => √(z s)) (-√(z t)/2) t := by
  have hp := Real.sqrt_pos.mpr hz
  convert hd.sqrt hz.ne' using 1
  field_simp
  nlinarith [Real.sq_sqrt hz.le]

theorem hasDerivAt_V :
    HasDerivAt (fun s => V (z s)) (Vdot (z t)) t := by
  have hp := Real.sqrt_pos.mpr hz
  have hnum : HasDerivAt (fun s => cos (z s) + z s * sin (z s))
      (-(z t)^2 * cos (z t)) t := by
    convert hd.cos.fun_add (hd.fun_mul hd.sin) using 1
    ring
  have hden : HasDerivAt (fun s => z s * √(z s)) (-(3/2)*(z t * √(z t))) t := by
    convert hd.fun_mul (sqrt_deriv hz hd) using 1
    ring
  convert hnum.fun_div hden (mul_pos hz hp).ne' using 1
  · rfl
  dsimp [Vdot, V]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

theorem hasDerivAt_Vdot :
    HasDerivAt (fun s => Vdot (z s)) (((3/2 : ℝ)^2 - (z t)^2) * V (z t)) t := by
  have hp := Real.sqrt_pos.mpr hz
  convert ((hasDerivAt_V hz hd).const_mul (3/2)).fun_sub
    ((sqrt_deriv hz hd).fun_mul hd.cos) using 1
  · rfl
  dsimp [Vdot, V]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

end Derivatives

theorem oscillator {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    HasDerivAt (fun s => V (frequency κ s)) (Vdot (frequency κ t)) t ∧
    HasDerivAt (fun s => Vdot (frequency κ s))
      (((3/2 : ℝ)^2 - (frequency κ t)^2) * V (frequency κ t)) t :=
  ⟨hasDerivAt_V (frequency_pos hκ t) (frequency_deriv κ t),
    hasDerivAt_Vdot (frequency_pos hκ t) (frequency_deriv κ t)⟩

theorem scaled_eq {κ : ℝ} (hκ : 0 < κ) :
    √κ * crest κ = 111/50 * (cos κ + κ * sin κ) - κ^2 * cos κ := by
  have hp := Real.sqrt_pos.mpr hκ
  unfold crest readout Vdot V
  field_simp
  ring_nf
  rw [Real.sq_sqrt hκ.le]
  ring

theorem scaled_limit :
    Tendsto (fun κ => √κ * crest κ) (𝓝[>] 0) (𝓝 (111/50)) := by
  let f : ℝ → ℝ := fun κ => 111/50 * (cos κ + κ * sin κ) - κ^2 * cos κ
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (111/50)) :=
    (hc.tendsto' 0 _ (by simp [f])).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact (scaled_eq hκ).symm

theorem divergence : Tendsto crest (𝓝[>] 0) atTop := by
  have h : Tendsto (fun κ : ℝ => √κ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ hκ
      exact Real.sqrt_pos.mpr hκ
  apply ((tendsto_inv_nhdsGT_zero.comp h).atTop_mul_pos (by norm_num) scaled_limit).congr'
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hκ).ne' _

/-- The order three-halves mode at the incoming interface z = 1. -/
theorem incoming_eq (T S : ℝ) :
    Wall.toWall (3/2) T S 1 ![0,0,V 1,Vdot 1] =
      ![-S * V 1, S * (3/2*T*V 1 - Vdot 1),
        3/2*V 1 - T*Vdot 1, T*V 1] := by
  funext i
  fin_cases i <;> simp [Wall.toWall_eq, Wall.beta, Wall.numerator]
  ring

private theorem abs_V_one : |V 1| ≤ 2 := by
  simp only [V, Real.sqrt_one, one_mul, div_one]
  exact (abs_add_le _ _).trans (by linarith [abs_cos_le_one 1, abs_sin_le_one 1])

private theorem abs_Vdot_one : |Vdot 1| ≤ 4 := by
  simp only [Vdot, Real.sqrt_one, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
  linarith [abs_V_one, abs_cos_le_one 1]

/-- A uniform incoming sup norm, independent of the window length. -/
theorem incoming_bound {T S : ℝ} (hT : |T| ≤ 1) (hS : |S| ≤ 1) :
    ‖Wall.toWall (3/2) T S 1 ![0,0,V 1,Vdot 1]‖ ≤ 7 := by
  have hm : |(3/2 : ℝ)| = 3/2 := abs_of_pos (by norm_num)
  have vs : |-S*V 1| ≤ 2 := by
    rw [abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right hS (abs_nonneg _)).trans (by simpa using abs_V_one)
  have vt : |T*V 1| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hT (abs_nonneg _)).trans (by simpa using abs_V_one)
  rw [incoming_eq, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)]
  intro i
  fin_cases i <;> dsimp
  · linarith [vs]
  · rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hS (abs_nonneg _)).trans ?_
    rw [one_mul]
    refine (abs_sub _ _).trans ?_
    rw [mul_assoc, abs_mul, hm]
    linarith [abs_Vdot_one]
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, hm, abs_mul]
    linarith [mul_le_mul_of_nonneg_right hT (abs_nonneg (Vdot 1)), abs_V_one, abs_Vdot_one]
  · linarith [vt]

/-- The nonzero incoming pair p,ρ also gives a uniform lower bound.
This prevents a varying normalization of the input from generating the gain. -/
theorem incoming_bounds {T S : ℝ} (h : S^2 + T^2 = 1) :
    1/2 ≤ ‖Wall.toWall (3/2) T S 1 ![0,0,V 1,Vdot 1]‖ ∧
    ‖Wall.toWall (3/2) T S 1 ![0,0,V 1,Vdot 1]‖ ≤ 7 := by
  constructor
  · have hv : 1 ≤ (V 1)^2 := by
      simp only [V, Real.sqrt_one, one_mul, div_one]
      have hs := Real.sin_pos_of_pos_of_lt_pi (x := 1) zero_lt_one
        (by linarith [Real.two_le_pi])
      nlinarith [Real.sin_sq_add_cos_sq 1, mul_pos Real.cos_one_pos hs]
    have he : (-S * V 1)^2 + (T * V 1)^2 = (V 1)^2 := by
      rw [mul_pow, mul_pow, neg_sq, ← add_mul, h, one_mul]
    rw [incoming_eq]
    by_contra! hsmall
    have hc := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)).mp hsmall.le
    have h₀ : |-S * V 1| ≤ 1/2 := hc 0
    have h₃ : |T * V 1| ≤ 1/2 := hc 3
    have hsq {x : ℝ} (hx : |x| ≤ 1/2) : x^2 ≤ 1/4 := by
      nlinarith [sq_abs x, abs_nonneg x]
    linarith [hsq h₀, hsq h₃]
  · apply incoming_bound
    · nlinarith [sq_abs T, sq_nonneg S]
    · nlinarith [sq_abs S, sq_nonneg T]

/-- An output perturbation small after rescaling preserves the leading
coefficient and the positive divergence. This includes arbitrary sequences. -/
theorem stable_scaled {ι : Type*} {l : Filter ι} {κ out : ι → ℝ}
    (hk : Tendsto κ l (𝓝[>] 0))
    (he : Tendsto (fun i => √(κ i) * (out i - crest (κ i))) l (𝓝 0)) :
    Tendsto (fun i => √(κ i) * out i) l (𝓝 (111/50)) ∧ Tendsto out l atTop := by
  have hs : Tendsto (fun i => √(κ i) * out i) l (𝓝 (111/50)) := by
    have h := he.add (scaled_limit.comp hk)
    rw [zero_add] at h
    apply h.congr
    intro i
    simp [Function.comp, mul_sub]
  have h0 := tendsto_nhdsWithin_iff.mp hk
  have h : Tendsto (fun i => √(κ i)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using h0.1.sqrt
    · filter_upwards [h0.2] with i hi
      exact Real.sqrt_pos.mpr hi
  refine ⟨hs, ?_⟩
  apply ((tendsto_inv_nhdsGT_zero.comp h).atTop_mul_pos (by norm_num) hs).congr'
  filter_upwards [h0.2] with i hi
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hi).ne' _

theorem stable {ι : Type*} {l : Filter ι} {κ out : ι → ℝ}
    (hk : Tendsto κ l (𝓝[>] 0))
    (he : Tendsto (fun i => out i - crest (κ i)) l (𝓝 0)) :
    Tendsto (fun i => √(κ i) * out i) l (𝓝 (111/50)) ∧ Tendsto out l atTop := by
  apply stable_scaled hk
  simpa using (tendsto_nhdsWithin_iff.mp hk).1.sqrt.mul he

/-! The other elementary half-integer order has a decaying crest. -/
namespace Half

def V (z : ℝ) : ℝ := cos z / √z
def Vdot (z : ℝ) : ℝ := 1/2 * V z + √z * sin z
def crest (κ : ℝ) : ℝ := readout (1/2) κ (V κ) (Vdot κ)

section Derivatives

variable {z : ℝ → ℝ} {t : ℝ} (hz : 0 < z t) (hd : HasDerivAt z (-z t) t)
include hz hd

theorem hasDerivAt_V :
    HasDerivAt (fun s => V (z s)) (Vdot (z t)) t := by
  have hp := Real.sqrt_pos.mpr hz
  convert hd.cos.fun_div (sqrt_deriv hz hd) hp.ne' using 1
  · rfl
  dsimp [Vdot, V]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

theorem hasDerivAt_Vdot :
    HasDerivAt (fun s => Vdot (z s)) (((1/2 : ℝ)^2 - (z t)^2) * V (z t)) t := by
  have hp := Real.sqrt_pos.mpr hz
  convert ((hasDerivAt_V hz hd).const_mul (1/2)).fun_add
    ((sqrt_deriv hz hd).fun_mul hd.sin) using 1
  · rfl
  dsimp [Vdot, V]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

end Derivatives

theorem factored_eq {κ : ℝ} (hκ : 0 < κ) :
    crest κ = √κ * (21/34 * cos κ + κ * sin κ) := by
  have hp := Real.sqrt_pos.mpr hκ
  unfold crest readout Vdot V
  field_simp
  ring_nf
  rw [Real.sq_sqrt hκ.le]
  ring

theorem scaled_limit :
    Tendsto (fun κ => crest κ / √κ) (𝓝[>] 0) (𝓝 (21/34)) := by
  let f : ℝ → ℝ := fun κ => 21/34 * cos κ + κ * sin κ
  have hc : Continuous f := by unfold f; fun_prop
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (21/34)) :=
    (hc.tendsto' 0 _ (by simp [f])).mono_left nhdsWithin_le_nhds
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [factored_eq hκ, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hκ).ne']

theorem decay : Tendsto crest (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun κ : ℝ => √κ) (𝓝[>] 0) (𝓝 √(0 : ℝ)) :=
    (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := scaled_limit.mul h
  rw [Real.sqrt_zero, mul_zero] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hκ).ne'

end Half
end Transition.Crest
