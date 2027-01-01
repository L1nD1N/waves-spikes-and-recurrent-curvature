module
public import Bianchi32.Residual
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric MeasureTheory
open scoped Topology ENNReal NNReal

/-! The signed ratio flow is complete. Its physical measure lives on the
positive sheet, where the fourth ratio is r/a. -/

def flow (t : ℝ) (y : Vec) : Vec := ratios (orbit y t)
def Sclock (y : Vec) (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, 2 * radial (orbit y u)
def density (y : Vec) : ℝ := weight y ^ 2 / y 3
def μ : Measure Vec := volume.withDensity (fun y => ENNReal.ofReal (density y))

lemma measurable_density : Measurable density := by
  exact (weight_smooth.continuous.measurable.pow_const 2).div (measurable_pi_apply _)

lemma density_pos {y : Vec} (hy : y ∈ positiveData) : 0 < density y :=
  div_pos (pow_pos (weight_pos y) _) hy

@[simp] theorem Sclock_zero (y : Vec) : Sclock y 0 = 0 := by simp [Sclock]

theorem derivSclock (y : Vec) (t : ℝ) :
    HasDerivAt (Sclock y) (2 * radial (orbit y t)) t := by
  have hc : Continuous (fun u => 2 * radial (orbit y u)) :=
    (show Continuous (fun q => 2 * radial q) by unfold radial; fun_prop).comp (orbit_path y).cont
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt

@[simp] theorem flow_zero (y : Vec) : flow 0 y = y := by
  rw [flow,orbit_zero,ratios_stateOf]

@[simp] theorem stateOf_flow (y : Vec) (t : ℝ) : stateOf (flow t y) = orbit y t :=
  stateOf_ratios ((orbit_path y).stays _) (a_pos (orbit_path y) (orbit_pos y) _)

theorem flow_add (y : Vec) (s t : ℝ) : flow (s+t) y = flow t (flow s y) := by
  simp only [flow,ratio_shift]

theorem flow_injective (t : ℝ) : Function.Injective (flow t) :=
  Function.LeftInverse.injective (g := flow (-t)) (fun y => by rw [←flow_add,add_neg_cancel,flow_zero])

theorem flow_positive (t : ℝ) {y : Vec} (hy : y ∈ positiveData) : flow t y ∈ positiveData := by
  have h : Sector (orbit y 0) := by
    rw [orbit_zero]
    exact ⟨(stateOf_space y).1,(stateOf_space y).2,mul_pos (weight_pos y) hy⟩
  have hs := (orbit_path y).sector h t
  exact div_pos hs.2.2 hs.2.1

theorem continuous_orbit_joint : Continuous (fun p : Vec × ℝ => orbit p.1 p.2) := by
  obtain ⟨C,hC⟩ := space_compact.exists_bound_of_continuousOn field_smooth.continuous.continuousOn
  apply continuous_prod_of_continuous_lipschitzWith' _ C.toNNReal _ continuous_orbit
  intro y
  apply lipschitzWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    (fun t => ((orbit_path y).ode t).differentiableAt)
  intro t
  rw [((orbit_path y).ode t).deriv]
  exact_mod_cast (hC _ ((orbit_path y).stays t)).trans (Real.le_coe_toNNReal C)

theorem continuous_Sclock_joint : Continuous (fun p : Vec × ℝ => Sclock p.1 p.2) := by
  have hc : Continuous (Function.uncurry (fun y u => 2 * radial (orbit y u))) :=
    (show Continuous (fun q => 2 * radial q) by unfold radial; fun_prop).comp continuous_orbit_joint
  exact intervalIntegral.continuous_parametric_primitive_of_continuous hc

theorem continuous_Sclock (t : ℝ) : Continuous (fun y => Sclock y t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y u => 2 * radial (orbit y u))
    ((show Continuous (fun q => 2 * radial q) by unfold radial; fun_prop).comp continuous_orbit_joint)
    0 t

theorem continuous_flow_joint : Continuous (fun p : Vec × ℝ => flow p.2 p.1) :=
  ratios_smooth.continuousOn.comp_continuous continuous_orbit_joint
    (fun p => a_pos (orbit_path p.1) (orbit_pos p.1) p.2)

theorem continuous_flow (t : ℝ) : Continuous (flow t) :=
  ratios_smooth.continuousOn.comp_continuous (continuous_orbit t)
    (fun y => a_pos (orbit_path y) (orbit_pos y) t)

def flowHomeomorph (t : ℝ) : Vec ≃ₜ Vec where
  toFun := flow t
  invFun := flow (-t)
  left_inv y := by rw [←flow_add,add_neg_cancel,flow_zero]
  right_inv y := by rw [←flow_add,neg_add_cancel,flow_zero]
  continuous_toFun := continuous_flow _
  continuous_invFun := continuous_flow _

theorem measurableSet_flow_image (t : ℝ) {A : Set Vec} (hA : MeasurableSet A) :
    MeasurableSet (flow t '' A) :=
  by
    have e : flow t '' A = flow (-t) ⁻¹' A := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        simpa [mem_preimage,←flow_add] using hx
      · intro hy
        exact ⟨flow (-t) y,hy,by rw [←flow_add,neg_add_cancel,flow_zero]⟩
    rw [e]
    exact (continuous_flow _).measurable hA

end Bianchi32
