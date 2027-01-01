module
public import Bianchi32.LogWalls
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
noncomputable section
namespace Bianchi32.LogVol
open BianchiZero BianchiPast BianchiAttractor Set
open scoped Real

/-! The smooth four-coordinate chart in the volume lemma. We use the
principal argument in (-π,π], keeping the cut and omitting only the set
where the polar radius is zero. The radius is in units of a. -/

/-- The scaled complex coordinate (Z/a,s/a). -/
def direction (d : Vec) : ℂ :=
  ⟨(d 0 - d 1 * d 2) / √3, d 2 * Real.cosh (Real.arsinh (d 1))⟩

def angle (q : State) : ℝ := (Complex.mk (zz q / √3) (ss q)).arg

def coords (d : Vec) : Vec :=
  let q := stateOf d
  ![mm q, uu q, yy q, angle q]

def scaled (T : ℝ) (d : Vec) : Vec :=
  let q := stateOf d
  ![mm q / T, uu q / T, vv q / T, angle q]

def domain : Set Vec :=
  {x | Real.exp (-x 0) ^ 2 + Real.exp (-x 1) ^ 2 < 1 ∧ x 3 ∈ Ioc (-π) π}

/-- Reciprocal of a, and the ratio r/a, respectively. -/
def A (x : Vec) := Real.exp (x 1) * Real.cosh (x 2)
def L (x : Vec) := A x * Real.exp (-x 0)
def radSq (x : Vec) := A x ^ 2 - Real.cosh (x 2) ^ 2 - L x ^ 2
def R (x : Vec) := √(radSq x)
def W (x : Vec) := R x * Real.sin (x 3) / Real.cosh (x 2)

def chart (x : Vec) : Vec :=
  ![√3 * (R x * Real.cos (x 3)) + Real.sinh (x 2) * W x,
    Real.sinh (x 2), W x, L x]

lemma A_pos (x : Vec) : 0 < A x := mul_pos (Real.exp_pos _) (Real.cosh_pos _)

lemma L_pos (x : Vec) : 0 < L x := mul_pos (A_pos x) (Real.exp_pos _)

lemma chart_pos (x : Vec) : chart x ∈ positiveData := L_pos x

lemma radSq_pos_iff (x : Vec) :
    0 < radSq x ↔ Real.exp (-x 0) ^ 2 + Real.exp (-x 1) ^ 2 < 1 := by
  have he : A x * Real.exp (-x 1) = Real.cosh (x 2) := by
    rw [A, Real.exp_neg]
    field_simp
  rw [iff_comm, ← mul_lt_mul_iff_right₀ (sq_pos_of_pos (A_pos x)), mul_one, mul_add,
    ← mul_pow, ← mul_pow, he, ← L, radSq]
  constructor <;> intro h <;> linarith

lemma radSq_pos {x : Vec} (hx : x ∈ domain) : 0 < radSq x := (radSq_pos_iff x).mpr hx.1

lemma R_pos {x : Vec} (hx : x ∈ domain) : 0 < R x := Real.sqrt_pos.mpr (radSq_pos hx)

lemma R_sq {x : Vec} (hx : x ∈ domain) : R x ^ 2 = radSq x :=
  Real.sq_sqrt (radSq_pos hx).le

lemma measurableSet_domain : MeasurableSet domain := by
  exact (isOpen_lt (show Continuous (fun x : Vec =>
    Real.exp (-x 0) ^ 2 + Real.exp (-x 1) ^ 2) by fun_prop)
    continuous_const).measurableSet.inter ((measurable_pi_apply 3) measurableSet_Ioc)

@[fun_prop] lemma continuous_chart : Continuous chart := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [chart, W, R, radSq, L, A] <;>
    fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')

lemma yy_eq (d : Vec) : yy (stateOf d) = Real.arsinh (d 1) := by
  simp [yy, stateOf, recover, (weight_pos d).ne']

lemma amp_eq (d : Vec) :
    amp (stateOf d) = weight d * Real.cosh (Real.arsinh (d 1)) := by
  apply (sq_eq_sq₀ (amp_pos (stateOf_space d).2).le
    (mul_pos (weight_pos d) (Real.cosh_pos _)).le).mp
  rw [amp_sq, mul_pow, Real.cosh_sq, Real.sinh_arsinh]
  simp [Bsq, stateOf, recover]
  ring

lemma direction_eq (d : Vec) :
    Complex.mk (zz (stateOf d) / √3) (ss (stateOf d)) = (weight d : ℂ) * direction d := by
  have h := weight_pos d
  apply Complex.ext
  · simp [zz, stateOf, recover, lead, direction]
    ring
  · simp only [ss, amp_eq, Complex.im_ofReal_mul]
    simp [stateOf, recover, direction]
    field_simp

lemma angle_eq (d : Vec) : angle (stateOf d) = (direction d).arg := by
  rw [angle, direction_eq, Complex.arg_real_mul _ (weight_pos d)]

lemma coords_eq (d : Vec) :
    coords d = ![-Real.log (weight d * d 3),
      -Real.log (weight d * Real.cosh (Real.arsinh (d 1))), Real.arsinh (d 1),
      (direction d).arg] := by
  have hu : uu (stateOf d) = -Real.log (amp (stateOf d)) := by
    rw [uu, amp, Real.log_sqrt (Bsq_pos (stateOf_space d).2).le, neg_div]
  simp [coords, hu, amp_eq, yy_eq, angle_eq, mm, show stateOf d 2 = weight d * d 3 by rfl]

@[fun_prop] lemma measurable_coords : Measurable coords := by
  have hw := weight_smooth.continuous
  have hy : Continuous (fun d : Vec => Real.arsinh (d 1)) :=
    Real.continuous_arsinh.comp (continuous_apply _)
  have hb : Continuous (fun d : Vec => Real.cosh (Real.arsinh (d 1))) :=
    Real.continuous_cosh.comp hy
  have hc : Continuous direction := by
    unfold direction
    simp only [Complex.mk_eq_add_mul_I]
    exact (Complex.continuous_ofReal.comp
      (show Continuous (fun d : Vec => (d 0 - d 1 * d 2) / √3) by fun_prop)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 2).mul hb)).mul continuous_const)
  apply Measurable.of_eval
  intro i
  fin_cases i <;> simp [coords_eq, -Real.cosh_arsinh]
  · exact (hw.mul (continuous_apply 3)).measurable.log
  · exact (hw.mul hb).measurable.log
  · exact hy.measurable
  · exact Complex.measurable_arg.comp hc.measurable

lemma mass_direction (d : Vec) :
    mass d = ‖direction d‖ ^ 2 + Real.cosh (Real.arsinh (d 1)) ^ 2 + d 3 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [direction, ← sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
    mul_pow, Real.cosh_sq, Real.sinh_arsinh, mass, lead]
  ring

lemma A_coords (d : Vec) : A (coords d) = (weight d)⁻¹ := by
  have hw := weight_pos d
  have hc := Real.cosh_pos (Real.arsinh (d 1))
  simp [A, coords_eq, Real.exp_neg, Real.exp_log (mul_pos hw hc), -Real.cosh_arsinh]
  field_simp

lemma L_coords {d : Vec} (hd : d ∈ positiveData) : L (coords d) = d 3 := by
  have h3 : 0 < d 3 := hd
  simp [L, A_coords, show coords d 0 = -Real.log (weight d * d 3) by rfl,
    Real.exp_log (mul_pos (weight_pos d) h3), (weight_pos d).ne']

lemma radSq_coords {d : Vec} (hd : d ∈ positiveData) : radSq (coords d) = ‖direction d‖ ^ 2 := by
  rw [radSq, L_coords hd, A_coords, weight, inv_inv, Real.sq_sqrt (mass_pos d).le,
    show coords d 2 = yy (stateOf d) by rfl, yy_eq, mass_direction]
  ring

lemma R_coords {d : Vec} (hd : d ∈ positiveData) : R (coords d) = ‖direction d‖ := by
  rw [R, radSq_coords hd, Real.sqrt_sq (norm_nonneg _)]

lemma coords_mem {d : Vec} (hd : d ∈ positiveData) (hn : d 2 ≠ 0) : coords d ∈ domain := by
  have h : direction d ≠ 0 := by
    intro he
    have hh := congrArg Complex.im he
    exact (mul_ne_zero hn (Real.cosh_pos _).ne') hh
  refine ⟨(radSq_pos_iff _).mp ?_, Complex.arg_mem_Ioc _⟩
  rw [radSq_coords hd]
  exact sq_pos_of_pos (norm_pos_iff.mpr h)

lemma chart_coords {d : Vec} (hd : d ∈ positiveData) : chart (coords d) = d := by
  have hy : coords d 2 = Real.arsinh (d 1) := yy_eq d
  have hφ : coords d 3 = (direction d).arg := angle_eq d
  have hw : W (coords d) = d 2 := by
    rw [W, R_coords hd, hφ, Complex.norm_mul_sin_arg, hy]
    exact mul_div_cancel_right₀ _ (Real.cosh_pos _).ne'
  ext i
  fin_cases i <;> simp [chart, hw, L_coords hd, R_coords hd, hy, hφ]
  simp only [direction]
  field_simp
  ring

lemma direction_chart (x : Vec) :
    direction (chart x) = (R x : ℂ) * (Complex.cos (x 3) + Complex.sin (x 3) * Complex.I) := by
  apply Complex.ext
  · simp [direction, chart, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [direction, chart, W, ← Complex.ofReal_cos, ← Complex.ofReal_sin, (Real.cosh_pos _).ne']

lemma mass_chart {x : Vec} (hx : x ∈ domain) : mass (chart x) = A x ^ 2 := by
  rw [mass_direction, direction_chart, norm_mul, Complex.norm_cos_add_sin_mul_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (R_pos hx), mul_one, R_sq hx]
  simp [chart, radSq]
  ring

lemma weight_chart {x : Vec} (hx : x ∈ domain) : weight (chart x) = (A x)⁻¹ := by
  rw [weight, mass_chart hx, Real.sqrt_sq (A_pos x).le]

lemma coords_chart {x : Vec} (hx : x ∈ domain) : coords (chart x) = x := by
  have hA := A_pos x
  have hu : (A x)⁻¹ * Real.cosh (x 2) = Real.exp (-x 1) := by
    rw [A, Real.exp_neg]
    have hc := Real.cosh_pos (x 2)
    field_simp
  have hm : (A x)⁻¹ * L x = Real.exp (-x 0) := by rw [L, inv_mul_cancel_left₀ hA.ne']
  rw [coords_eq, direction_chart, Complex.arg_mul_cos_add_sin_mul_I (R_pos hx) hx.2,
    weight_chart hx]
  ext i
  fin_cases i <;> simp [chart, hu, hm]

lemma chart_injOn : InjOn chart domain := by
  intro x hx y hy he
  rw [← coords_chart hx, he, coords_chart hy]

end Bianchi32.LogVol
