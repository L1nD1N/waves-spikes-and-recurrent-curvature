module
public import Bianchi32.JacTangent

@[expose] public section
noncomputable section
namespace Bianchi32.Variation
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology NNReal

/-! Identify the matrix from the augmented equation as the actual spatial
derivative on a neighborhood of each point at time zero. -/

def spatial (z : Vec × ℝ) : Tangent := fderiv ℝ (flow z.2) z.1

theorem tube (x : Vec) {ε : ℝ} (hε : 0 < ε) :
    ∃ r K : ℝ, 0 < r ∧ r < ε ∧ 0 ≤ K ∧ K*r ≤ 1/2 ∧
      (∀ y ∈ closedBall x 1, ‖fderiv ℝ (lifted 0) y‖ ≤ K) ∧
      ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc (-r) r, flow t z ∈ closedBall x 1 := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
    ((lifted_smooth 0).continuous_fderiv one_ne_zero).continuousOn
  have hh : ∀ᶠ z in 𝓝 (x,(0:ℝ)), flow z.2 z.1 ∈ closedBall x 1 :=
    continuous_flow_joint.continuousAt (by simp only [flow_zero]; exact closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨u,hu,v,hv,hs⟩ := mem_nhds_prod_iff.mp hh
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp hv
  rw [Real.closedBall_eq_Icc,zero_add,zero_sub] at hb'
  let K := |C|+1
  let r := min (ε/2) (min b (1/2/K))
  have hk : 0 < K := by unfold K; positivity
  have hr : r ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hr' : r ≤ 1/2/K := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,K,by unfold r; positivity,(min_le_left _ _).trans_lt (half_lt_self hε),hk.le,
    by rw [mul_comm]; exact (le_div_iff₀ hk).mp hr',?_,?_⟩
  · intro y hy
    exact (hC y hy).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  · filter_upwards [hu] with y hy
    intro t ht
    have hmem : (y,t) ∈ u ×ˢ v := ⟨hy,hb' (Icc_subset_Icc (neg_le_neg hr) hr ht)⟩
    have hres := hs hmem
    exact hres

theorem identify (x : Vec) {P : Vec × ℝ → Tangent} {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ᶠ y in 𝓝 x, P (y,0) = ContinuousLinearMap.id ℝ Vec ∧
      ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => P (y,s))
        ((fderiv ℝ (lifted 0) (flow t y)).comp (P (y,t))) t) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)), HasFDerivAt (flow z.2) (P z) z.1 := by
  obtain ⟨r,K,hr,hr',hk,hs,hb,ht⟩ := tube x hε
  have hf : ContDiff ℝ 1 (fderiv ℝ (lifted 0)) := (smooth_lifted 0).fderiv_right (by simp)
  obtain ⟨k,hl⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall x 1) (isCompact_closedBall _ _)
  have H (y : Vec) (hy : ∀ᶠ z in 𝓝 y, ∀ t ∈ Icc (-r) r, flow t z ∈ closedBall x 1)
      (hp : P (y,0) = ContinuousLinearMap.id ℝ Vec ∧
        ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun s => P (y,s))
          ((fderiv ℝ (lifted 0) (flow t y)).comp (P (y,t))) t)
      (t : ℝ) (ht : t ∈ Icc (-r) r) :
      HasFDerivAt (flow t) (P (y,t)) y := by
    refine variation_hasFDerivAt ((lifted_smooth 0).differentiable one_ne_zero)
      (convex_closedBall x 1) hr hk hs hb hl (φ := flow) (P := fun s => P (y,s))
      flow_zero ?_ hp.1 ?_ t ht
    · exact hy.mono fun z hz u hu => ⟨deriv_flow z u,hz u hu⟩
    · intro u hu
      exact hp.2 u ⟨(neg_lt_neg hr').trans_le hu.1,hu.2.trans_lt hr'⟩
  have hh : ∀ᶠ z in 𝓝 (x,(0:ℝ)), z.2 ∈ Icc (-r) r :=
    continuous_snd.continuousAt (Icc_mem_nhds (neg_lt_zero.mpr hr) hr)
  filter_upwards [continuous_fst.continuousAt.eventually hP,
    continuous_fst.continuousAt.eventually ht.eventually_nhds, hh] with z hp hy hz
  exact H z.1 hy hp z.2 hz

theorem local_regular (x : Vec) :
    ∀ᶠ z in 𝓝 (x,(0:ℝ)),
      DifferentiableAt ℝ (flow z.2) z.1 ∧ ContinuousAt spatial z := by
  obtain ⟨P,ε,hε,hc,hP⟩ := tangent_local x
  have hi := identify x hε hP
  filter_upwards [hi,hc,hi.eventually_nhds] with z hd hc' hloc
  exact ⟨hd.differentiableAt,hc'.congr (hloc.mono fun _ h => h.fderiv.symm)⟩

theorem derivative_zero (x : Vec) :
    HasDerivAt (fun t => fderiv ℝ (flow t) x) (fderiv ℝ (lifted 0) x) 0 := by
  obtain ⟨P,ε,hε,_,hP⟩ := tangent_local x
  have hi := identify x hε hP
  obtain ⟨h0,hd⟩ := hP.self_of_nhds
  have hh := hd 0 ⟨neg_lt_zero.mpr hε,hε⟩
  rw [flow_zero,h0,ContinuousLinearMap.comp_id] at hh
  refine hh.congr_of_eventuallyEq ?_
  have hc : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
  exact (hc.continuousAt.eventually hi).mono fun _ h => h.fderiv

end Bianchi32.Variation
