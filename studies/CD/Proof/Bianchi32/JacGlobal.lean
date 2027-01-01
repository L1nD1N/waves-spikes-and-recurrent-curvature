module
public import Bianchi32.JacLocal

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology

/-! Propagate the spatial derivative using the flow law. The local
regularity relation works both forward and backward at every point,
so preconnectedness of the entire time line suffices. -/

namespace Variation

def Regular (t : ℝ) (x : Vec) : Prop :=
  (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (flow t) y) ∧ ContinuousAt (fderiv ℝ (flow t)) x

theorem near_regular (x : Vec) :
    ∀ᶠ p in 𝓝 (x,(0:ℝ)), Regular p.2 p.1 := by
  filter_upwards [local_regular x,(local_regular x).eventually_nhds] with z h h'
  have hc : Continuous (fun y : Vec => (y,z.2)) := continuous_id.prodMk continuous_const
  exact ⟨(hc.continuousAt.eventually h').mono fun _ h => h.1,h.2.comp (f := fun y : Vec => (y,z.2)) (g := spatial) hc.continuousAt⟩

theorem flow_eq_comp (s t : ℝ) : flow (s+t) = flow t ∘ flow s :=
  funext fun y => flow_add y s t

theorem Regular.add {x : Vec} {s t : ℝ} (hs : Regular s x)
    (ht : Regular t (flow s x)) : Regular (s+t) x := by
  have hc := (continuous_flow s).continuousAt (x := x)
  have he := hc.eventually ht.1
  rw [Regular,flow_eq_comp]
  constructor
  · filter_upwards [hs.1,he] with y h1 h2
    exact h2.comp y h1
  · have h := (ht.2.comp hc).clm_comp hs.2
    apply h.congr
    filter_upwards [hs.1,he] with y h1 h2
    exact (fderiv_comp y h2 h1).symm

theorem regular_time (x : Vec) (t : ℝ) : Regular t x := by
  have hnear (r : ℝ) : ∀ᶠ s in 𝓝 r, Regular r x ↔ Regular s x := by
    have hc : Continuous (fun s : ℝ => flow s x) :=
      continuous_iff_continuousAt.mpr fun s => (deriv_flow x s).continuousAt
    have ha : Tendsto (fun s => (flow r x,s-r)) (𝓝 r) (𝓝 (flow r x,(0:ℝ))) := by
      simpa only [sub_self] using (continuous_const.prodMk
        (continuous_id'.sub continuous_const)).tendsto (f := fun s : ℝ => (flow r x,s-r)) r
    have hb : Tendsto (fun s => (flow s x,r-s)) (𝓝 r) (𝓝 (flow r x,(0:ℝ))) := by
      simpa only [sub_self] using (hc.prodMk
        (continuous_const.sub continuous_id')).tendsto (f := fun s : ℝ => (flow s x,r-s)) r
    filter_upwards [ha.eventually (near_regular (flow r x)),hb.eventually (near_regular (flow r x))]
      with s hs hr
    constructor
    · intro h
      simpa only [add_sub_cancel] using h.add hs
    · intro h
      simpa only [add_sub_cancel] using h.add hr
  have he : Regular 0 x ↔ Regular t x := by
    apply isPreconnected_univ.induction₂ (fun r s => Regular r x ↔ Regular s x)
    · intro r _
      simpa only [nhdsWithin_univ] using hnear r
    · exact fun _ _ _ _ _ _ h1 h2 => h1.trans h2
    · exact fun _ _ _ _ h => h.symm
    · exact mem_univ _
    · exact mem_univ _
  exact he.mp (near_regular x).self_of_nhds

end Variation

open Variation

theorem contDiff_flow (t : ℝ) : ContDiff ℝ 1 (flow t) :=
  contDiff_one_iff_fderiv.mpr ⟨fun y => (regular_time y t).1.self_of_nhds,
    continuous_iff_continuousAt.mpr fun y => (regular_time y t).2⟩

theorem flow_chain (y : Vec) (s t : ℝ) :
    fderiv ℝ (flow (s+t)) y =
      (fderiv ℝ (flow t) (flow s y)).comp (fderiv ℝ (flow s) y) := by
  rw [flow_eq_comp]
  exact fderiv_comp y ((contDiff_flow t).differentiable one_ne_zero _)
    ((contDiff_flow s).differentiable one_ne_zero _)

theorem flow_split (y : Vec) (s t : ℝ) :
    fderiv ℝ (flow t) y =
      (fderiv ℝ (flow (t-s)) (flow s y)).comp (fderiv ℝ (flow s) y) := by
  rw [←flow_chain,add_sub_cancel]

theorem continuous_spatial : Continuous spatial := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y,t⟩
  have hc : Continuous (fun z : Vec × ℝ => (flow t z.1, z.2-t)) :=
    ((continuous_flow t).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)
  have h := (local_regular (flow t y)).self_of_nhds.2
  have he : ContinuousAt (fun z : Vec × ℝ => spatial (flow t z.1,z.2-t)) (y,t) :=
    h.comp_of_eq hc.continuousAt (by simp)
  have hf : Continuous (fun z : Vec × ℝ => fderiv ℝ (flow t) z.1) :=
    ((contDiff_flow t).continuous_fderiv one_ne_zero).comp continuous_fst
  exact (he.clm_comp hf.continuousAt).congr (.of_forall fun z => (flow_split z.1 t z.2).symm)

theorem variational_flow (y : Vec) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ (flow s) y)
      ((fderiv ℝ (lifted 0) (flow t y)).comp (fderiv ℝ (flow t) y)) t := by
  have hh := (derivative_zero (flow t y)).scomp_of_eq t ((hasDerivAt_id' t).sub_const t)
    (sub_self t).symm
  rw [one_smul] at hh
  have he := hh.clm_comp (hasDerivAt_const t (fderiv ℝ (flow t) y))
  rw [ContinuousLinearMap.comp_zero,add_zero] at he
  exact he.congr_of_eventuallyEq (.of_forall fun s => flow_split y t s)

end Bianchi32
