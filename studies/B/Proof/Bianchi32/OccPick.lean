module
public import Bianchi32.OccSublevel
public import Bianchi32.OccCuspTerminal

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

open Transport

variable {O : Set Data} (W : Window O)

def edgeBad (T z : ℝ) (U : Set Vec) (i : ℕ) :=
  {x : Vec | x ∈ W.D ∧ z^2*T ≤ 1 + I (orbit x (grid W T i)) ∧
    1 ≤ vv (orbit x (grid W T i)) ∧
    LogVol.signedScaled T (flow (grid W T i) x) ∈ U}

def allowance (z : ℝ) := z^5 / (4*√3*W.C^2)

theorem allowance_pos {z : ℝ} (hz : 0 < z) : 0 < allowance W z := by
  have := W.Cpos
  unfold allowance
  positivity

theorem edge_sum {T z : ℝ} {U : Set Vec} (ht : 2*W.C ≤ T) (hz : 0 < z)
    (hu : volume U ≤ ENNReal.ofReal (allowance W z)) :
    ∑ i ∈ indices W T, μ.real (edgeBad W T z U i) ≤ T*z := by
  have hc := W.Cpos
  have hT : 0 < T := by linarith
  have hv := (signed_volume hT U).trans (mul_le_mul_right hu _)
  rw [←ENNReal.ofReal_mul (by positivity)] at hv
  have hM : 0 < (z^2*T/W.C)^2 := by positivity
  apply le_of_mul_le_mul_left _ hM
  have : 0 < allowance W z := allowance_pos W hz
  have he : (z^2*T/W.C)^2*(T*z) = 4*√3*T^3*allowance W z := by
    unfold allowance
    field_simp
  rw [he]
  refine grid_bound W (T := T) hM (by positivity) hv ?_
  rintro i hi x ⟨hx,hI,hv,hu⟩
  refine ⟨hx,⟨⟨flow_positive _ (W.sector hx),?_⟩,hu⟩,
    jac_level W (by positivity) (hI.trans (grid_supp W ht hi hx))⟩
  rw [stateOf_flow]
  exact hv

def remove (T z : ℝ) (U : Set Vec) (i : ℕ) :=
  early W T z i ∪ edgeBad W T z U i

theorem retained {T z : ℝ} {U : Set Vec} {i : ℕ} {x : Vec}
    (ht : 2*W.C ≤ T) (hR : 1 ≤ z^5*T) (hi : i ∈ indices W T)
    (hx : x ∈ W.D) (h : x ∉ remove W T z U i) :
    total (orbit x (grid W T i)) ≤ 8*T ∧ z^2*T ≤ 1 + I (orbit x (grid W T i)) ∧
    (∀ j : Wall, z^5*T ≤ coord j (walls (orbit x (grid W T i)))) ∧
    LogVol.signedScaled T (flow (grid W T i) x) ∉ U := by
  have hs : z^2*T ≤ 1+I (orbit x (grid W T i)) :=
    le_of_not_ge (fun hu => h (Or.inl (Or.inl ⟨hx,hu⟩)))
  have hh (j : Wall) : z^5*T ≤ coord j (walls (orbit x (grid W T i))) :=
    le_of_not_ge (fun hu => h (Or.inl (Or.inr ⟨hx,hs,j,hu⟩)))
  have hu := (grid_total W ht hi hx).2
  rw [stateOf_flow] at hu
  exact ⟨hu,hs,hh,fun hg => h (Or.inr ⟨hx,hs,hR.trans (hh .curvature),hg⟩)⟩

theorem pick_time :
    ∃ B : ℝ, 0 < B ∧ ∀ T z : ℝ, 2*W.C ≤ T → 0 < z → z ≤ 1 → 1 ≤ z^5*T →
      ∀ U : Set Vec, volume U ≤ ENNReal.ofReal (allowance W z) →
      ∃ (s : ℝ) (bad : Set Vec), s ∈ Icc T (11/10*T) ∧ bad ⊆ W.D ∧
        μ.real bad ≤ B*z ∧ ∀ x ∈ W.D, x ∉ bad →
          total (orbit x s) ≤ 8*T ∧ z^2*T ≤ 1+I (orbit x s) ∧
          (∀ i : Wall, z^5*T ≤ coord i (walls (orbit x s))) ∧
          LogVol.signedScaled T (flow s x) ∉ U := by
  obtain ⟨K,hK,H⟩ := early_sum W
  have hc := W.Cpos
  refine ⟨(K+1)*(30*W.C),by positivity,?_⟩
  intro T z ht hz hz' hR U hu
  have hT : 0 < T := by linarith
  have he : ∑ i ∈ indices W T, μ.real (remove W T z U i) ≤ (K+1)*T*z := by
    refine (Finset.sum_le_sum (s := indices W T)
      (fun i _ => measureReal_union_le (μ := μ)
        (early W T z i) (edgeBad W T z U i))).trans ?_
    rw [Finset.sum_add_distrib,add_mul,one_mul,add_mul]
    exact add_le_add (H T z ht hz hz' hR) (edge_sum W ht hz hu)
  have he' : ∃ i ∈ indices W T, μ.real (remove W T z U i) ≤ (K+1)*(30*W.C)*z := by
    by_contra! h
    have hn : (indices W T).Nonempty :=
      ⟨0, Finset.mem_range.mpr (Nat.ceil_pos.mpr (by positivity))⟩
    have hlt := (Finset.sum_lt_sum_of_nonempty hn h).trans_le he
    rw [Finset.sum_const,nsmul_eq_mul,indices,Finset.card_range] at hlt
    have hle := (div_le_iff₀ (by positivity : 0 < 30*W.C)).mp (Nat.le_ceil (T/(30*W.C)))
    linarith only [hlt,mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ (K+1)*z)]
  obtain ⟨i,hi,hb⟩ := he'
  refine ⟨grid W T i,remove W T z U i,grid_mem W hi,?_,hb,
    fun _ hx h => retained W ht hR hi hx h⟩
  rintro x ((h|h)|h) <;> exact h.1

end Bianchi32.Occ
