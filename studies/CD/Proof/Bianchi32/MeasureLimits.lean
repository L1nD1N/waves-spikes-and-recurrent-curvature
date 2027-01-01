module
public import Bianchi32.MeasureSeparation
public import Bianchi32.Statement
public import Bianchi32.Activation

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

lemma pair_of_large {q : State} (h : Sector q) {e : ℝ} (he : 0 < e)
    (hr : e < q 2) (hp : e < q 3 ^ 2 ∨ e < q 4 ^ 2) :
    pair (max (-Real.log e) (-Real.log e/2)) q := by
  refine ⟨le_max_of_le_left (neg_le_neg (Real.log_le_log he hr.le)),?_⟩
  rcases hp with hb|hn
  · left
    have H := Real.log_le_log he (show e ≤ Bsq q by unfold Bsq; linarith [sq_nonneg (q 5)])
    unfold uu
    exact le_max_of_le_right (by linarith)
  · right
    have hb : ss q^2 ≤ 1 := by
      nlinarith only [sphere h.1 h.2.1,sq_nonneg (zz q),sq_nonneg (q 2),Bsq_pos h.2.1]
    have hn' : q 4^2 ≤ ee q := by
      rw [← s_norm h.2.1]
      exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (Bsq_pos h.2.1).le) hb
    have H : e ≤ Real.exp (-2*vv q) := by
      have hh : ee q = Real.exp (-2*vv q) := Lane.size_exp .curve h.2.1 h.2.2
      exact (hn.le.trans hn').trans_eq hh
    have hl := Real.log_le_log he H
    rw [Real.log_exp] at hl
    exact le_max_of_le_right (by linarith)

theorem no_pair_limit {x : Vec} (hx : x ∈ positiveData) (hs : separated x)
    {q : State} (hq : MapClusterPt q atTop (orbit x)) (hr : 0 < q 2) :
    q 3 = 0 ∧ q 4 = 0 := by
  by_contra hn
  have hh : 0 < max (q 3 ^ 2) (q 4 ^ 2) := by
    by_contra! h
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    exact hn ⟨by nlinarith,by nlinarith⟩
  obtain ⟨e,he,hsmall⟩ := exists_between (lt_min hr hh)
  have hc : Continuous (fun p : State => min (p 2) (max (p 3 ^ 2) (p 4 ^ 2))) := by fun_prop
  have hf := hq.frequently (hc.continuousAt.eventually (lt_mem_nhds hsmall))
  obtain ⟨t,ht,ht'⟩ := (hf.and_eventually (hs (max (-Real.log e) (-Real.log e/2)))).exists
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  exact ht' (pair_of_large (sector hx t) he h₁ (lt_max_iff.mp h₂))

def goodData : Set Vec := {x | x ∈ positiveData ∧ x ∈ basin ∧ separated x}

theorem good_full : ∀ᵐ x ∂volume, x ∈ luData → x ∈ goodData := by
  have hn : ∀ᵐ x : Vec ∂volume, x 3 ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    rw [volume_pi]
    exact Measure.pi_hyperplane _ _ _
  have hb : ∀ᵐ x : Vec ∂volume, x ∈ basin := ae_iff.mpr basin_full
  filter_upwards [hn,hb,separated_ae] with x hx h hsep hd
  have hp : x ∈ positiveData := lt_of_le_of_ne hd hx.symm
  exact ⟨hp,h,hsep hp⟩

theorem single_limits {x : Vec} (h : x ∈ goodData) : omegaSet (orbit x) ⊆ singles := by
  have hp : x ∈ luData := (show 0 < x 3 from h.1).le
  have H := (sector_membership hp (orbit_zero x)
    ((equations_match _).mpr (orbit_path x))).mp h.2.1
  intro q hq
  rcases H hq with (((((hk|hr)|hb)|hd)|hn)|hm)
  · exact Or.inl (Or.inl (Or.inl hk))
  · exact Or.inl (Or.inl (Or.inr hr))
  · exact Or.inl (Or.inr hb)
  · exact (hd.2.2 (no_pair_limit h.1 h.2.2 hq hd.2.1).1).elim
  · exact Or.inr hn
  · exact (hm.1.2.2.2 (no_pair_limit h.1 h.2.2 hq hm.2).2).elim

end Bianchi32.Occ
