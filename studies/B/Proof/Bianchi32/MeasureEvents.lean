module
public import Bianchi32.MeasureBands

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

variable {O : Set Data} (W : Window O)

def event (B R : ℝ) (i : ℕ) : Set Vec :=
  {x | x ∈ W.D ∧ pair B (orbit x (grid W 0 i)) ∧
       R ≤ 1 + I (orbit x (grid W 0 i)) ∧ 1 + I (orbit x (grid W 0 i)) ≤ 2*R}

lemma grid_pos (i : ℕ) : 0 ≤ grid W 0 i := by
  have := W.Cpos
  unfold grid
  positivity

lemma band_events {B R : ℝ} (hb : 1 ≤ B) (hr : 1 ≤ R) :
    μ (⋃ i, event W B R i) ≤ ENNReal.ofReal ((2*price B*W.C^2) * R⁻¹) := by
  have hC := W.Cpos
  have hr' : 0 < R := by linarith
  have hb' : 0 < B := by linarith
  have hP : 0 ≤ price B := by unfold price; positivity
  rw [measure_iUnion_eq_iSup_accumulate]
  apply iSup_le
  intro n
  let s := Finset.range (n+1)
  have he : accumulate (event W B R) n ⊆ ⋃ i ∈ s, event W B R i := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩
  have hg := grid_bound W (T := 0) (M := (R/W.C)^2) (s := s)
    (b := event W B R) (by positivity) (show 0 ≤ price B * (2*R) by positivity)
    (band_bound hb (by linarith : 1 ≤ 2*R)) (by
      intro i _ x hx
      refine ⟨hx.1,?_,?_⟩
      · have hp : flow (grid W 0 i) x ∈ positiveData := by
          exact div_pos (sector (W.sector hx.1) _).2.2 (sector (W.sector hx.1) _).2.1
        exact ⟨hp,by rw [stateOf_flow]; exact hx.2.1,by rw [stateOf_flow]; exact hx.2.2.2⟩
      · rw [two_mul,Real.exp_add,←sq]
        apply pow_le_pow_left₀ (by positivity)
        rw [div_le_iff₀ hC, mul_comm]
        exact hx.2.2.1.trans (W.supp x hx.1 _ (grid_pos W i)))
  have hsum : ∑ i ∈ s, μ.real (event W B R i) ≤ (2*price B*W.C^2)*R⁻¹ := by
    apply le_of_mul_le_mul_left _ (show 0 < (R/W.C)^2 by positivity)
    apply hg.trans_eq
    field_simp
  refine (measure_mono he).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hsum)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  exact Finset.sum_le_sum fun i _ => (ofReal_measureReal
    (W.finite_sub (show event W B R i ⊆ W.D from fun _ h => h.1))).symm.le

theorem pair_grid_ae {B : ℝ} (hb : 1 ≤ B) :
    ∀ᵐ x ∂μ, x ∈ W.D → ∀ᶠ i : ℕ in atTop, ¬pair B (orbit x (grid W 0 i)) := by
  have H : Summable (fun k : ℕ => (2*price B*W.C^2)*((2:ℝ)^k)⁻¹) := by
    simp_rw [← inv_pow]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  filter_upwards [ae_eventually_notMem
    ((tsum_le_tsum (Pi.le_def.mpr (fun k : ℕ => band_events W hb
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k))))).trans_lt H.tsum_ofReal_lt_top).ne]
    with x h hx
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (W.C + B + 6*(2:ℝ)^K))] with i hi hp
  let q := orbit x (grid W 0 i)
  have hs : Sector q := sector (W.sector hx) _
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (show 1 ≤ 1+I q from
    le_add_of_nonneg_right (Growth.I_nonneg hs.1 hs.2.2 hs.2.1)) (by norm_num : (1:ℝ)<2)
  have hi' : (i:ℝ) ≤ grid W 0 i := by
    unfold grid
    nlinarith [W.big,Nat.cast_nonneg (α := ℝ) i]
  have hq : (i:ℝ) ≤ W.C + (mm q + 2*ll q) := hi'.trans (W.escape x hx _ (grid_pos W i))
  have hkK : K ≤ k := by
    by_contra! hlt
    have hh := hk'.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hlt)
    have hm : mm q ≤ B := hp.1
    linarith only [hm,hi,hq,hh,(cusp_components hs).1]
  apply hK k hkK
  rw [pow_succ,mul_comm] at hk'
  exact mem_iUnion.mpr ⟨i,hx,hp,hk,hk'.le⟩

end Bianchi32.Occ
