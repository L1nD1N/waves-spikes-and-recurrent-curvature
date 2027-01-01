module
public import Bianchi32.LogVol

@[expose] public section
noncomputable section
namespace Bianchi32.LogVol
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory
open scoped ENNReal Real

/-! On each sheet use v = log cosh y and scale the three logarithms.
The last coordinate is either the unchanged angle or its negative. -/

def change (T σ : ℝ) (x : Vec) : Vec :=
  ![x 0 / T, x 1 / T, Real.log (Real.cosh (x 2)) / T, σ * x 3]

def sheet (b : Bool) : Set Vec :=
  {x | 1 ≤ Real.log (Real.cosh (x 2)) ∧ (0 < x 2 ↔ b = true)}

def dChange (T σ : ℝ) (x : Vec) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi ![T⁻¹ • component 0, T⁻¹ • component 1,
    T⁻¹ • ((Real.cosh (x 2))⁻¹ • (Real.sinh (x 2) • component 2)),
    σ • component 3]

theorem vv_eq (d : Vec) : vv (stateOf d) = Real.log (Real.cosh (yy (stateOf d))) := by
  have he : uu (stateOf d) = -Real.log (amp (stateOf d)) := by
    rw [uu,amp,Real.log_sqrt (Bsq_pos (stateOf_space d).2).le,neg_div]
  rw [vv,he,ll,amp_eq,yy_eq,show stateOf d 5 = weight d from rfl,
    Real.log_mul (weight_pos d).ne' (Real.cosh_pos _).ne']
  ring

@[fun_prop] theorem continuous_change (T σ : ℝ) : Continuous (change T σ) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [change] <;> fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')

theorem measurableSet_sheet (b : Bool) : MeasurableSet (sheet b) := by
  have hc : Continuous (fun x : Vec => Real.log (Real.cosh (x 2))) :=
    (Real.continuous_cosh.comp (continuous_apply _)).log (fun _ => (Real.cosh_pos _).ne')
  have hs : MeasurableSet {x : Vec | 0 < x 2} :=
    (isOpen_lt continuous_const (continuous_apply _)).measurableSet
  change MeasurableSet ({x : Vec | 1 ≤ Real.log (Real.cosh (x 2))} ∩
    {x : Vec | 0 < x 2 ↔ b = true})
  apply (isClosed_le (continuous_const (y := 1)) hc).measurableSet.inter
  cases b
  · simp only [Bool.false_eq_true,iff_false]
    exact hs.compl
  · simpa using hs

theorem deriv_change (x : Vec) (T σ : ℝ) : HasFDerivAt (change T σ) (dChange T σ x) x := by
  apply hasFDerivAt_pi'.mpr
  intro i
  fin_cases i
  · exact ((deriv_component x 0).mul_const T⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  · exact ((deriv_component x 1).mul_const T⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  · exact (((deriv_component x 2).cosh.log (Real.cosh_pos _).ne').mul_const T⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => div_eq_mul_inv _ _)
  · exact (deriv_component x 3).const_mul σ

theorem det_change (x : Vec) (T σ : ℝ) :
    (dChange T σ x).det = (Real.sinh (x 2) / Real.cosh (x 2)) / T^3 * σ := by
  let diag : Vec := ![T⁻¹,T⁻¹,T⁻¹ * ((Real.cosh (x 2))⁻¹ * Real.sinh (x 2)),σ]
  have he : LinearMap.toMatrix' (dChange T σ x).toLinearMap = Matrix.diagonal diag := by
    ext i j
    rw [LinearMap.toMatrix'_apply,Matrix.diagonal_apply]
    change dChange T σ x (Pi.single j 1) i = _
    fin_cases i <;> simp [dChange,diag,component,Pi.single_apply]
  change (dChange T σ x).toLinearMap.det = _
  rw [←LinearMap.det_toMatrix',he,Matrix.det_diagonal,Fin.prod_univ_four]
  dsimp [diag]
  ring

variable {T σ : ℝ} {b : Bool}

theorem change_injOn (hT : 0 < T) (hσ : |σ| = 1) (b : Bool) :
    InjOn (change T σ) (sheet b) := by
  have hn : σ ≠ 0 := by intro h; simp [h] at hσ
  intro x hx y hy he
  have h (i : Fin 4) := congrFun he i
  have h₂ : Real.log (Real.cosh (x 2)) = Real.log (Real.cosh (y 2)) :=
    (div_left_inj₀ hT.ne').mp (h 2)
  have hc := Real.log_injOn_pos (Real.cosh_pos _) (Real.cosh_pos _) h₂
  have he' : |x 2| = |y 2| :=
    le_antisymm (Real.cosh_le_cosh.mp hc.le) (Real.cosh_le_cosh.mp hc.ge)
  ext i
  fin_cases i
  · exact (div_left_inj₀ hT.ne').mp (h 0)
  · exact (div_left_inj₀ hT.ne').mp (h 1)
  · change x 2 = y 2
    have hs := hx.2.trans hy.2.symm
    by_cases h₀ : 0 < x 2
    · rwa [abs_of_pos h₀,abs_of_pos (hs.mp h₀)] at he'
    · simpa only [abs_of_nonpos (not_lt.mp h₀),
        abs_of_nonpos (not_lt.mp (mt hs.mpr h₀)),neg_inj] using he'
  · exact mul_left_cancel₀ hn (h 3)

theorem change_cost {x : Vec} (hx : x ∈ sheet b) (hT : 0 < T) (hσ : |σ| = 1) :
    1 ≤ 2*T^3 * |(dChange T σ x).det| := by
  let y := x 2
  have hc : 2 ≤ Real.cosh y := by
    have hu := Real.exp_le_exp.mpr hx.1
    rw [Real.exp_log (Real.cosh_pos _)] at hu
    exact (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]).trans hu
  have hs : Real.cosh y ≤ 2*|Real.sinh y| := by
    nlinarith [Real.cosh_sq y,sq_abs (Real.sinh y),abs_nonneg (Real.sinh y)]
  have hp := Real.cosh_pos y
  rw [det_change,abs_mul,hσ,mul_one,abs_div,abs_div,
    abs_of_pos (Real.cosh_pos _),abs_of_pos (pow_pos hT 3)]
  change 1 ≤ 2*T^3 * (|Real.sinh y| / Real.cosh y / T^3)
  field_simp
  linarith


theorem volume_change (hT : 0 < T) (hσ : |σ| = 1) (b : Bool) (s : Set Vec) :
    volume (sheet b ∩ change T σ ⁻¹' s) ≤ ENNReal.ofReal (2*T^3) * volume s := by
  let Q := toMeasurable volume s
  let U := sheet b ∩ change T σ ⁻¹' Q
  have hm : MeasurableSet U := (measurableSet_sheet b).inter
    ((continuous_change T σ).measurable (measurableSet_toMeasurable _ _))
  have hs : sheet b ∩ change T σ ⁻¹' s ⊆ U :=
    inter_subset_inter_right _ (preimage_mono (subset_toMeasurable _ _))
  have hu : change T σ '' U ⊆ Q := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  calc
    _ ≤ volume U := measure_mono hs
    _ = ∫⁻ _ in U, (1:ℝ≥0∞) := by rw [setLIntegral_const,one_mul]
    _ ≤ ∫⁻ x in U, ENNReal.ofReal (2*T^3) * ENNReal.ofReal |(dChange T σ x).det| := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm] with x hx
      rw [←ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.one_le_ofReal.mpr (change_cost hx.1 hT hσ)
    _ = ENNReal.ofReal (2*T^3) * volume (change T σ '' U) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_abs_det_fderiv_eq_addHaar_image volume hm
          (fun x _ => (deriv_change x T σ).hasFDerivWithinAt)
          ((change_injOn hT hσ b).mono inter_subset_left)]
    _ ≤ ENNReal.ofReal (2*T^3) * volume Q := mul_le_mul_right (measure_mono hu) _
    _ = _ := by rw [measure_toMeasurable]

/-- Sheet of the data space, with the cutoff in unscaled v. -/
def dataSheet (b : Bool) : Set Vec :=
  {d | d ∈ positiveData ∧ 1 ≤ vv (stateOf d) ∧ (0 < yy (stateOf d) ↔ b = true)}

/-- In the signed-angle convention, the angle is lifted on the lower
sheet as minus the argument of (Z,s). -/
def signedScaled (T : ℝ) (d : Vec) : Vec :=
  let q := stateOf d
  ![mm q / T, uu q / T, vv q / T, if 0 < yy q then angle q else -angle q]

theorem dataSheet_eq (b : Bool) :
    dataSheet b = positiveData ∩ coords ⁻¹' sheet b := by
  ext d
  simp only [dataSheet,mem_ofPred_eq,mem_inter_iff,mem_preimage,sheet,vv_eq]
  rfl

theorem measurableSet_dataSheet (b : Bool) : MeasurableSet (dataSheet b) := by
  rw [dataSheet_eq]
  exact data_open.measurableSet.inter (measurable_coords (measurableSet_sheet _))

theorem scaled_eq (T : ℝ) (d : Vec) : scaled T d = change T 1 (coords d) := by
  simp [scaled,change,coords,vv_eq]

theorem signed_eq (T : ℝ) (d : Vec) :
    signedScaled T d = change T (if 0 < yy (stateOf d) then 1 else -1) (coords d) := by
  by_cases h : 0 < yy (stateOf d) <;> simp [h,signedScaled,change,coords,vv_eq]

@[fun_prop] theorem measurable_scaled (T : ℝ) : Measurable (scaled T) := by
  have he : scaled T = change T 1 ∘ coords := funext (scaled_eq T)
  rw [he]
  exact (continuous_change _ _).measurable.comp measurable_coords

@[fun_prop] theorem measurable_signedScaled (T : ℝ) : Measurable (signedScaled T) := by
  have he : signedScaled T = (fun d => if 0 < coords d 2 then
      change T 1 (coords d) else change T (-1) (coords d)) := by
    ext d
    rw [signed_eq]
    change change T (if 0 < coords d 2 then 1 else -1) (coords d) _ = _
    split <;> rfl
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const
    ((measurable_pi_apply _).comp measurable_coords))
    ((continuous_change _ _).measurable.comp measurable_coords)
    ((continuous_change _ _).measurable.comp measurable_coords)

theorem dataSheet_bound {f : Vec → Vec} (hT : 0 < T) (hσ : |σ| = 1)
    (hf : ∀ d ∈ dataSheet b, f d = change T σ (coords d)) (s : Set Vec) :
    μ (dataSheet b ∩ f ⁻¹' s) ≤ ENNReal.ofReal (2*√3*T^3) * volume s := by
  have hs : dataSheet b ∩ f ⁻¹' s ⊆ positiveData ∩ coords ⁻¹' (sheet b ∩ change T σ ⁻¹' s) := by
    intro d hd
    have hh := hd.1
    rw [dataSheet_eq] at hh
    exact ⟨hh.1,hh.2,show change T σ (coords d) ∈ s by rw [←hf d hd.1]; exact hd.2⟩
  apply (measure_mono hs).trans
  apply (coords_bound _).trans
  apply (mul_le_mul_right (volume_change hT hσ b s) _).trans_eq
  rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity),show √3*(2*T^3) = 2*√3*T^3 by ring]

theorem scaled_bound (hT : 0 < T) (b : Bool) (s : Set Vec) :
    μ (dataSheet b ∩ scaled T ⁻¹' s) ≤ ENNReal.ofReal (2*√3*T^3) * volume s :=
  dataSheet_bound hT abs_one (fun d _ => scaled_eq T d) s

theorem signedScaled_bound (hT : 0 < T) (b : Bool) (s : Set Vec) :
    μ (dataSheet b ∩ signedScaled T ⁻¹' s) ≤ ENNReal.ofReal (2*√3*T^3) * volume s := by
  apply dataSheet_bound (σ := if b then 1 else -1) hT (by split <;> norm_num) _ s
  intro d hd
  simp only [signed_eq,hd.2.2]

end Bianchi32.LogVol
