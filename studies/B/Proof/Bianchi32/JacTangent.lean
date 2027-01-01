module
public import Bianchi32.JacEquation

@[expose] public section
noncomputable section
namespace Bianchi32.Variation
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology NNReal

/-! Local continuous solutions of the matrix variational equation.
The position and the putative spatial derivative are solved together.
Uniqueness for the position equation identifies the first projection with
the complete trajectory in the original ratio chart. -/

abbrev Tangent := Vec →L[ℝ] Vec

def tangentField (p : Vec × Tangent) : Vec × Tangent :=
  (lifted 0 p.1, (fderiv ℝ (lifted 0) p.1).comp p.2)

theorem tangentField_smooth : ContDiff ℝ 1 tangentField := by
  have h : ContDiff ℝ 1 (fderiv ℝ (lifted 0)) :=
    (smooth_lifted 0).fderiv_right (by simp)
  exact ((lifted_smooth 0).comp contDiff_fst).prodMk ((h.comp contDiff_fst).clm_comp contDiff_snd)

theorem tangent_projection {f : ℝ → Vec × Tangent} {y : Vec} {ε : ℝ}
    (hε : 0 < ε) (h0 : (f 0).1 = y)
    (hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt f (tangentField (f t)) t) :
    ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => (f s).2)
      ((fderiv ℝ (lifted 0) (flow t y)).comp (f t).2) t := by
  have hu : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => (f s).1) (lifted 0 (f t).1) t := by
    intro t ht
    exact (hasFDerivAt_fst (p := f t)).comp_hasDerivAt t (hd t ht)
  have he := Continuation.agree (lifted_smooth 0) isOpen_Ioo isPreconnected_Ioo
    (f := fun s => (f s).1) (g := fun s => flow s y) hu
    (fun s _ => deriv_flow y s) (show (0:ℝ) ∈ Ioo (-ε) ε from ⟨neg_lt_zero.mpr hε,hε⟩)
    (h0.trans (flow_zero y).symm)
  intro t ht
  have hh : (f t).1 = flow t y := he ht
  rw [←hh]
  exact (hasFDerivAt_snd (p := f t)).comp_hasDerivAt t (hd t ht)

theorem tangent_local (x : Vec) :
    ∃ (P : Vec × ℝ → Tangent) (ε : ℝ), 0 < ε ∧
      (∀ᶠ z in 𝓝 (x,(0:ℝ)), ContinuousAt P z) ∧
      ∀ᶠ y in 𝓝 x, P (y,0) = ContinuousLinearMap.id ℝ Vec ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => P (y,s))
          ((fderiv ℝ (lifted 0) (flow t y)).comp (P (y,t))) t := by
  let e := ContinuousLinearMap.id ℝ Vec
  obtain ⟨ε,hε,a,r,L,K,hr,hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (tangentField_smooth.contDiffAt (x := (x,e)))
  obtain ⟨α,hα,hc⟩ := (hpl 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  simp only [zero_add,zero_sub] at hα hc
  let g : Vec × ℝ → (Vec × Tangent) × ℝ := fun z => ((z.1,e),z.2)
  have hg : Continuous g := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hb : ∀ᶠ y in 𝓝 x, (y,e) ∈ closedBall (x,e) r :=
    (continuous_id.prodMk continuous_const).continuousAt
      (closedBall_mem_nhds _ (show (0:ℝ) < r from hr))
  refine ⟨fun z => (α (g z)).2,ε,hε,?_,?_⟩
  · have hh' : ∀ᶠ z in 𝓝 (x,(0:ℝ)),
        closedBall (x,e) r ×ˢ Icc (-ε) ε ∈ 𝓝 (g z) := by
      have hh₀ : closedBall (x,e) r ×ˢ Icc (-ε) ε ∈ 𝓝 (g (x,0)) :=
        prod_mem_nhds (closedBall_mem_nhds _ (show (0:ℝ) < r from hr))
          (Icc_mem_nhds (neg_lt_zero.mpr hε) hε)
      exact hg.continuousAt.eventually (eventually_eventually_nhds.mpr hh₀)
    filter_upwards [hh'] with z hz
    exact ((hc.continuousAt hz).comp hg.continuousAt).snd
  · filter_upwards [hb] with y hy
    obtain ⟨h0,hd⟩ := hα (y,e) hy
    refine ⟨congrArg Prod.snd h0,?_⟩
    exact tangent_projection (f := fun s => α ((y,e),s)) hε (congrArg Prod.fst h0)
      (fun s hs => (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))

end Bianchi32.Variation
