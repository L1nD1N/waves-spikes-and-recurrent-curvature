module
public import Bianchi32.OccGrid
public import Bianchi32.OccCusp

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

variable {O : Set Data} (W : Window O)

def sublevel (T R : ℝ) (i : ℕ) :=
  {x : Vec | x ∈ W.D ∧ 1 + I (orbit x (grid W T i)) ≤ R}

lemma grid_supp {T : ℝ} (ht : 2*W.C ≤ T) {i : ℕ} (hi : i ∈ indices W T)
    {x : Vec} (hx : x ∈ W.D) :
    1+I (orbit x (grid W T i)) ≤ W.C * Real.exp (Sclock x (grid W T i)) :=
  W.supp x hx _ ((show 0 ≤ T by linarith [W.Cpos]).trans (grid_mem W hi).1)

lemma jac_level {R : ℝ} (hR : 0 ≤ R) {s : ℝ}
    (h : R ≤ W.C * Real.exp s) : (R / W.C)^2 ≤ Real.exp (2*s) := by
  rw [two_mul,Real.exp_add,←sq]
  exact pow_le_pow_left₀ (div_nonneg hR W.Cpos.le)
    ((div_le_iff₀ W.Cpos).mpr (by linarith)) _

theorem sublevel_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ T R : ℝ, 2*W.C ≤ T → 0 < R →
      ∑ i ∈ indices W T, μ.real (sublevel W T R i) ≤ B*T*√(R/T) := by
  obtain ⟨K,hK,vol⟩ := cusp_volume
  have hc := W.Cpos
  refine ⟨32*K*W.C^2,by positivity,?_⟩
  intro T R ht hR
  have hT : 0 < T := by linarith
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 4)
  have cut {r : ℝ} (hr : r < 1) (i : ℕ) : sublevel W T r i = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro x ⟨hx,h⟩
    obtain ⟨hs,ha,hm⟩ := sector (W.sector hx) (grid W T i)
    linarith only [h,hr,Growth.I_nonneg hs hm ha]
  induction k generalizing R with
  | zero =>
    rw [pow_zero] at hk
    simp only [cut hk,measureReal_empty,Finset.sum_const_zero]
    positivity
  | succ k ih =>
    by_cases hr : R < 1
    · simp only [cut hr,measureReal_empty,Finset.sum_const_zero]
      positivity
    have H := ih (R := R/4) (by positivity) (by rw [pow_succ] at hk; linarith)
    let b i := sublevel W T R i \ sublevel W T (R/4) i
    have hh : (R/4/W.C)^2 * ∑ i ∈ indices W T, μ.real (b i) ≤ K*T*R^2*√(R/T) := by
      refine grid_bound W (T := T) (by positivity) (by positivity)
        (vol T R hT (le_of_not_gt hr)) ?_
      rintro i hi x ⟨⟨hx,he⟩,hne⟩
      obtain ⟨hl,hu⟩ := grid_total W ht hi hx
      refine ⟨hx,⟨flow_positive _ (W.sector hx),hl,hu,?_⟩,jac_level W (by positivity) ?_⟩
      · rw [stateOf_flow]; exact he
      · apply le_trans _ (grid_supp W ht hi hx)
        exact le_of_not_ge (fun h => hne ⟨hx,h⟩)
    have h₁ : ∑ i ∈ indices W T, μ.real (b i) ≤ 16*K*W.C^2*T*√(R/T) := by
      apply le_of_mul_le_mul_left _ (show 0 < (R/4/W.C)^2 by positivity)
      exact hh.trans_eq (by field_simp; ring)
    have h₂ : (√(R/4/T)) = (√(R/T))/2 := by
      rw [show R/4/T = (R/T)/4 by ring,Real.sqrt_div (by positivity)]
      rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    have h₃ : ∑ i ∈ indices W T, μ.real (sublevel W T R i) ≤
        ∑ i ∈ indices W T, (μ.real (sublevel W T (R/4) i) + μ.real (b i)) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hv : sublevel W T (R/4) i ∪ b i ⊆ W.D :=
        union_subset (fun _ hx => hx.1) (fun _ hx => hx.1.1)
      refine (measureReal_mono ?_ (W.finite_sub hv)).trans (measureReal_union_le _ _)
      intro x hx
      exact or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩
    rw [Finset.sum_add_distrib] at h₃
    rw [h₂] at H
    linarith only [h₁,H,h₃]

def scarce (T z : ℝ) (i : ℕ) :=
  {x : Vec | x ∈ W.D ∧ z^2*T ≤ 1+I (orbit x (grid W T i)) ∧
    ∃ j : Wall, coord j (walls (orbit x (grid W T i))) ≤ z^5*T}

theorem scarce_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ T z : ℝ, 2*W.C ≤ T → 0 < z → z ≤ 1 → 1 ≤ z^5*T →
      ∑ i ∈ indices W T, μ.real (scarce W T z i) ≤ B*T*z := by
  obtain ⟨K,hK,vol⟩ := thin_volume
  have hc := W.Cpos
  refine ⟨K*W.C^2,by positivity,?_⟩
  intro T z ht hz hz' hR
  have hT : 0 < T := by linarith
  have hh : (z^2*T/W.C)^2 * ∑ i ∈ indices W T, μ.real (scarce W T z i) ≤ K*T^2*(z^5*T) := by
    refine grid_bound W (T := T) (by positivity) (by positivity)
      (vol T (z^5*T) hR (mul_le_of_le_one_left hT.le (pow_le_one₀ hz.le hz'))) ?_
    rintro i hi x ⟨hx,he,hj⟩
    refine ⟨hx,⟨flow_positive _ (W.sector hx),(grid_total W ht hi hx).2,?_⟩,
      jac_level W (by positivity) (he.trans (grid_supp W ht hi hx))⟩
    rw [stateOf_flow]
    exact hj
  apply le_of_mul_le_mul_left _ (show 0 < (z^2*T/W.C)^2 by positivity)
  exact hh.trans_eq (by field_simp)

def early (T z : ℝ) (i : ℕ) := sublevel W T (z^2*T) i ∪ scarce W T z i

theorem early_sum :
    ∃ B : ℝ, 0 < B ∧ ∀ T z : ℝ, 2*W.C ≤ T → 0 < z → z ≤ 1 → 1 ≤ z^5*T →
      ∑ i ∈ indices W T, μ.real (early W T z i) ≤ B*T*z := by
  obtain ⟨K,hK,H⟩ := sublevel_sum W
  obtain ⟨B,hB,G⟩ := scarce_sum W
  refine ⟨K+B,by positivity,?_⟩
  intro T z ht hz hz' hR
  have hT : 0 < T := by linarith [W.Cpos]
  have h₁ := H T (z^2*T) ht (by positivity)
  rw [mul_div_cancel_right₀ _ hT.ne',Real.sqrt_sq hz.le] at h₁
  apply (Finset.sum_le_sum (s := indices W T)
    (fun i _ => measureReal_union_le (μ := μ)
      (sublevel W T (z^2*T) i) (scarce W T z i))).trans
  rw [Finset.sum_add_distrib,add_mul,add_mul]
  exact add_le_add h₁ (G T z ht hz hz' hR)

end Bianchi32.Occ
