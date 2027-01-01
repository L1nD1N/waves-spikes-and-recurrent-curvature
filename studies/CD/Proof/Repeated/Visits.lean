module
public import Bianchi51.Main

@[expose] public section
noncomputable section
namespace Repeated
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Occ
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

/-! Late interior visits to a curvature center. The cumulative clock is
estimated on the original orbit, with the original time origin. -/

private def Supported (x : Vec) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → 1 + I (orbit x t) ≤ C * Real.exp (Sclock x t)

private theorem supported_compact {D : Set Vec} (hc : IsCompact D) (hd : D ⊆ positiveData) :
    ∀ᵐ x ∂μ, x ∈ D → Supported x := by
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (cont_total hd 0)
  have hc' : 8 ≤ |L| + 8 := le_add_of_nonneg_left (abs_nonneg L)
  have h0 (x) (hx : x ∈ D) : total (orbit x 0) ≤ |L| + 8 := by
    have h := hL _ hx
    rw [Real.norm_eq_abs] at h
    linarith [le_abs_self L,le_abs_self (total (orbit x 0))]
  filter_upwards [ae_control hd hc' hc.measurableSet h0] with x hx h
  exact support_growth ⟨x,hd h⟩ (hx h).2

private theorem supported_ae : ∀ᵐ x ∂volume, x ∈ positiveData → Supported x := by
  let : LocallyCompactSpace Data := data_open.locallyCompactSpace
  have hh (n : ℕ) := supported_compact
    ((isCompact_compactCovering Data n).image (continuous_subtype_val (p := (· ∈ positiveData))))
    (by rintro x ⟨d,_,rfl⟩; exact d.property)
  have he : ∀ᵐ x ∂μ, x ∈ positiveData → Supported x := by
    filter_upwards [ae_all_iff.mpr hh] with x hx hd
    obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hd⟩ : Data)
    exact hx n ⟨⟨x,hd⟩,hn,rfl⟩
  have hn := (withDensity_apply_eq_zero' measurable_density.ennreal_ofReal.aemeasurable).mp
    (ae_iff.mp he)
  apply ae_iff.mpr
  apply measure_mono_null _ hn
  intro x hx
  have hd : x ∈ positiveData := by by_contra h; exact hx (fun h' => (h h').elim)
  exact ⟨(ENNReal.ofReal_pos.mpr (density_pos hd)).ne',hx⟩

/-- Linear lower bound for the exponential clock at every time with z ≤ 1. -/
theorem clock_lower_ae :
    ∀ᵐ x ∂volume, x ∈ positiveData → ∃ c : ℝ, 0 < c ∧
      ∀ t : ℝ, 0 ≤ t → orbit x t 1 ≤ 1 → c*t ≤ Real.exp (Sclock x t) := by
  filter_upwards [supported_ae] with x h hx
  obtain ⟨C,hC,hc⟩ := h hx
  refine ⟨(3*C+2)⁻¹, by positivity, ?_⟩
  intro t ht hz
  obtain ⟨hs,ha,hr⟩ := sector hx t
  have hm := (walls_nonneg hs hr ha).1
  have hI := support_lower hs hr ha
  have hT := (clock_bounds hx ht).1
  unfold total at hT
  rw [inv_mul_le_iff₀ (by positivity : 0 < 3*C+2)]
  nlinarith only [hc t ht, hI, hT, Real.add_one_le_exp (Sclock x t),
    Real.exp_pos (Sclock x t), mul_le_mul_of_nonneg_right hz hm]

/-- The center of strength 3/2 in Hubble coordinates, before the sign choice. -/
def visitCenter : State := ![-1, 2/25, 0, 0, 12 * Real.sqrt 3 / 25, 0]

theorem visitCenter_mem : visitCenter ∈ singles := by
  refine Or.inr ⟨⟨⟨?_,?_⟩,rfl,rfl,?_⟩,rfl⟩
  · norm_num [gauss,visitCenter,mul_pow,div_pow,Real.sq_sqrt]
  · norm_num [codazzi,visitCenter]
  · change 12 * Real.sqrt 3 / 25 ≠ 0
    exact (by positivity : 0 < 12 * Real.sqrt 3 / 25).ne'

private theorem signed_visit {x : Vec}
    (h : omegaSet (orbit x) ∪ Bianchi51.flip '' omegaSet (orbit x) = singles) :
    ∃ q ∈ omegaSet (orbit x), q = visitCenter ∨ q = Bianchi51.flip visitCenter := by
  have hc := visitCenter_mem
  rw [← h] at hc
  rcases hc with hq | ⟨q,hq,he⟩
  · exact ⟨_,hq,Or.inl rfl⟩
  · exact ⟨q,hq,Or.inr (by rw [← he,Bianchi51.flip_twice])⟩

theorem visits_quantitative :
    ∀ᵐ x ∂volume, x ∈ luData → x ∈ positiveData ∧
      ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
        Tendsto (fun j => Sclock x (T j)) atTop atTop ∧
        (∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c*T j ≤ Real.exp (Sclock x (T j))) ∧
        ∃ q : State, (q = visitCenter ∨ q = Bianchi51.flip visitCenter) ∧
          Tendsto (fun j => orbit x (T j)) atTop (𝓝 q) := by
  filter_upwards [Bianchi51.typical_attractor,good_full,clock_lower_ae] with x h h' hc hx
  have hp := (h' hx).1
  obtain ⟨c,hc',hl⟩ := hc hp
  obtain ⟨q,hq,hs⟩ := signed_visit (h hx)
  change MapClusterPt q atTop (orbit x) at hq
  obtain ⟨T,ht,hT⟩ := hq.exists_seq_tendsto
  have hz : q 1 < 1 := by rcases hs with rfl|rfl <;> norm_num [Bianchi51.flip,visitCenter]
  have hev : ∀ᶠ j in atTop, c*T j ≤ Real.exp (Sclock x (T j)) := by
    filter_upwards [hT.eventually (eventually_ge_atTop (0:ℝ)),
      (ht.apply_nhds 1).eventually_lt_const hz] with j hj hj'
    exact hl _ hj hj'.le
  refine ⟨hp,T,hT,?_,⟨c,hc',hev⟩,q,hs,ht⟩
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hT.eventually (eventually_ge_atTop (Real.exp b / c)),hev] with j hj hj'
  exact Real.exp_le_exp.mp (((div_le_iff₀' hc').mp hj).trans hj')

/-- Along one actual orbit, the sign is fixed on the chosen subsequence. -/
theorem visits :
    ∀ᵐ x ∂volume, x ∈ luData → x ∈ positiveData ∧
      ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
        Tendsto (fun j => Sclock x (T j)) atTop atTop ∧
        ∃ q : State, q 5 = 0 ∧ q 2 = 0 ∧ q 4 ≠ 0 ∧ q 0 = -1 ∧ 0 < 2 - q 1 ∧
          Tendsto (fun j => orbit x (T j)) atTop (𝓝 q) := by
  filter_upwards [visits_quantitative] with x h hx
  obtain ⟨hp,T,hT,hs,_,q,hq,hl⟩ := h hx
  refine ⟨hp,T,hT,hs,q,?_,?_,?_,?_,?_,hl⟩ <;>
    rcases hq with rfl|rfl <;> norm_num [Bianchi51.flip,visitCenter]

end Repeated
