module
public import Bianchi32.JacGlobal

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric Variation
open scoped Topology

/-! The derivatives in the state and time variables are jointly continuous.
Together they give continuous differentiability of the ratio flow. -/

namespace Variation

def temporal (z : Vec × ℝ) : ℝ →L[ℝ] Vec :=
  ContinuousLinearMap.toSpanSingleton ℝ (lifted 0 (flow z.2 z.1))

theorem continuous_temporal : Continuous temporal :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ Vec (ContinuousLinearMap.id ℝ ℝ)).continuous).comp
    ((lifted_smooth 0).continuous.comp continuous_flow_joint)

theorem has_joint (z : Vec × ℝ) :
    HasStrictFDerivAt (fun p : Vec × ℝ => flow p.2 p.1)
      ((spatial z).coprod (temporal z)) z := by
  exact hasStrictFDerivAt_uncurry_coprod (f := fun y t => flow t y)
    (f₁ := fun y t => spatial (y,t)) (f₂ := fun y t => temporal (y,t))
    (.of_forall fun p => ((contDiff_flow p.2).differentiable one_ne_zero p.1).hasFDerivAt)
    (.of_forall fun p => (deriv_flow p.1 p.2).hasFDerivAt)
    continuous_spatial.continuousAt continuous_temporal.continuousAt

theorem continuous_joint_derivative :
    Continuous (fun z : Vec × ℝ => (spatial z).coprod (temporal z)) := by
  have hx := continuous_spatial.clm_comp
    (continuous_const (y := ContinuousLinearMap.fst ℝ Vec ℝ))
  have ht := continuous_temporal.clm_comp
    (continuous_const (y := ContinuousLinearMap.snd ℝ Vec ℝ))
  exact (hx.add ht).congr fun z => by apply ContinuousLinearMap.ext; intro p; rfl

end Variation

theorem contDiff_flow_joint : ContDiff ℝ 1 (fun p : Vec × ℝ => flow p.2 p.1) :=
  contDiff_one_iff_fderiv.mpr ⟨fun z => (has_joint z).hasFDerivAt.differentiableAt,
    continuous_joint_derivative.congr fun z => (has_joint z).hasFDerivAt.fderiv.symm⟩

theorem contDiff_orbit_joint : ContDiff ℝ 1 (fun p : Vec × ℝ => orbit p.1 p.2) := by
  have hs : ContDiff ℝ 1 stateOf := stateOf_smooth.of_le (by simp)
  simpa only [Function.comp_def,stateOf_flow] using hs.comp contDiff_flow_joint

end Bianchi32
