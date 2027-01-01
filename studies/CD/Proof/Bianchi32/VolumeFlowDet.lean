module
public import Bianchi32.JacBase

@[expose] public section
noncomputable section
namespace Bianchi32.VolumeFlow
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory
open scoped Topology ENNReal

def jac (y : Vec) (t : ℝ) : ℝ := (fderiv ℝ (flow t) y).det

def Diff : Prop := ∀ t : ℝ, Differentiable ℝ (flow t)
def Vary : Prop := ∀ y : Vec, HasDerivAt (fun t => fderiv ℝ (flow t) y)
  (fderiv ℝ (lifted 0) y) 0

theorem flow_zero_deriv (y : Vec) :
    fderiv ℝ (flow 0) y = ContinuousLinearMap.id ℝ Vec := by
  rw [show flow 0 = id from funext flow_zero,fderiv_id]

theorem jac_zero (y : Vec) : jac y 0 = 1 := by
  rw [jac,flow_zero_deriv]
  exact LinearMap.det_id

theorem jac_add (hd : Diff) (y : Vec) (s t : ℝ) :
    jac y (s+t) = jac (flow s y) t * jac y s := by
  have he : flow (s+t) = flow t ∘ flow s := funext fun x => flow_add x s t
  unfold jac
  rw [he,fderiv_comp _ (hd t _) (hd s _)]
  exact LinearMap.det_comp _ _

theorem deriv_jac_zero (hv : Vary) (y : Vec) :
    HasDerivAt (jac y) (divergence (lifted 0) y) 0 := by
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (hv y)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let F (t : ℝ) := t⁻¹ • (fderiv ℝ (flow t) y - ContinuousLinearMap.id ℝ Vec)
  have hc : Tendsto F (𝓝[≠] 0) (𝓝 (fderiv ℝ (lifted 0) y)) := by
    simpa only [F,zero_add,flow_zero_deriv] using h
  have hp : Tendsto (fun t => (F t,t)) (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ (lifted 0) y,0)) :=
    hc.prodMk_nhds nhdsWithin_le_nhds
  have ht := (continuous_quotient.tendsto _).comp hp
  rw [quotient_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hn
  change t ≠ 0 at hn
  have he : linStep (F t) t = fderiv ℝ (flow t) y := by
    unfold F
    rw [linStep,smul_inv_smul₀ hn,add_sub_cancel]
  rw [zero_add,jac_zero,jac,←he,expand_det,smul_eq_mul,add_sub_cancel_left,inv_mul_cancel_left₀ hn]
  rfl

theorem deriv_jac (hd : Diff) (hv : Vary) (y : Vec) (t : ℝ) :
    HasDerivAt (jac y) (divergence (lifted 0) (flow t y) * jac y t) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := hasDerivAt_iff_tendsto_slope_zero.mp (deriv_jac_zero hv (flow t y))
  refine (h.mul_const (jac y t)).congr fun s => ?_
  rw [zero_add,jac_zero,jac_add hd,smul_eq_mul,smul_eq_mul]
  ring

theorem density_formula (y : Vec) (t : ℝ) :
    density (flow t y) = (orbit y t 5)^2 / (orbit y t 2 / orbit y t 5) := by
  have he : weight (flow t y) = orbit y t 5 := congrFun (stateOf_flow y t) 5
  rw [density,he]
  rfl

theorem point_flow (y : Vec) (t : ℝ) : point 0 (flow t y) = orbit y t := by
  have h (x : Vec) : spread 0 x = x := by ext i; fin_cases i <;> simp [spread]
  rw [point,h,stateOf_flow]

theorem deriv_density {y : Vec} (hy : y ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => density (flow s y))
      ((4*radial (orbit y t)-divergence (lifted 0) (flow t y)) * density (flow t y)) t := by
  have hq : 0 < orbit y t 2 / orbit y t 5 := flow_positive t hy
  simp only [density_formula,divergence_lifted,point_flow]
  convert! (((orbit_path y).A' t).pow 2).div
      (ratio_deriv (orbit_path y) (orbit_pos y) t) hq.ne' using 1
  simp only [Nat.cast_zero,zero_add,div_one,dA,E,D,speed,Nat.cast_ofNat,Nat.reduceSub,Pi.pow_apply]
  generalize he : orbit y t 2 / orbit y t 5 = a at hq ⊢
  field_simp
  ring

theorem density_jac (hd : Diff) (hv : Vary) {y : Vec} (hy : y ∈ positiveData) (t : ℝ) :
    density (flow t y) * jac y t = density y * Real.exp (2*Sclock y t) := by
  let f (s : ℝ) := density (flow s y) * jac y s * Real.exp (-(2*Sclock y s))
  have hs (s : ℝ) : HasDerivAt f 0 s := by
    convert! ((deriv_density hy s).mul (deriv_jac hd hv y s)).mul
      ((derivSclock y s).const_mul 2).neg.exp using 1
    simp only [Pi.mul_apply]
    ring
  have he := is_const_of_deriv_eq_zero (fun s => (hs s).differentiableAt)
    (fun s => (hs s).deriv) t 0
  simp only [f,flow_zero,jac_zero,mul_one,Sclock_zero,mul_zero,neg_zero,Real.exp_zero] at he
  rw [Real.exp_neg,←div_eq_mul_inv] at he
  exact (div_eq_iff (Real.exp_pos _).ne').mp he

theorem measure_formula (hd : Diff) (hv : Vary) (t : ℝ) {A : Set Vec}
    (hA : MeasurableSet A) (ha : A ⊆ positiveData) :
    μ (flow t '' A) = ∫⁻ y in A, ENNReal.ofReal (Real.exp (2*Sclock y t)) ∂μ := by
  have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (2*Sclock y t))) :=
    (continuous_const.mul (continuous_Sclock _)).rexp.measurable.ennreal_ofReal
  rw [μ,withDensity_apply _ (measurableSet_flow_image t hA),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hA
      (fun x _ => (hd t x).hasFDerivAt.hasFDerivWithinAt) (flow_injective t).injOn,
    setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_density.ennreal_ofReal hm hA]
  apply setLIntegral_congr_fun hA
  intro y hy
  have he := density_jac hd hv (ha hy) t
  have hp := density_pos (ha hy)
  have hj : 0 < jac y t := pos_of_mul_pos_right
    (he.symm ▸ mul_pos hp (Real.exp_pos _) : 0 < density (flow t y) * jac y t)
    (density_pos (flow_positive t (ha hy))).le
  change ENNReal.ofReal |jac y t| * ENNReal.ofReal (density (flow t y)) =
    ENNReal.ofReal (density y) * ENNReal.ofReal _
  rw [abs_of_pos hj,mul_comm,←ENNReal.ofReal_mul (density_pos (flow_positive t (ha hy))).le,
    he,ENNReal.ofReal_mul hp.le]

theorem exp_bound (hd : Diff) (hv : Vary) (t : ℝ) {A : Set Vec} {L : ℝ}
    (hA : MeasurableSet A) (ha : A ⊆ positiveData) (h : ∀ y ∈ A, L ≤ Sclock y t) :
    ENNReal.ofReal (Real.exp (2*L)) * μ A ≤ μ (flow t '' A) := by
  rw [measure_formula hd hv t hA ha,←setLIntegral_const]
  refine setLIntegral_mono' hA (fun x hx => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  linarith only [h x hx]

end Bianchi32.VolumeFlow
