module
public import Bianchi32.Chamber
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.MeasureTheory.Covering.DensityTheorem

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open MeasureTheory Metric
open scoped ENNReal

/-! A density point has witnesses in shifted balls even if the shift is
large relative to the radius. The relative factor must be fixed before
taking the small-scale limit. -/
def Thick (S : Set ℝ) (p : ℝ) : Prop :=
  ∀ (y δ : ℕ → ℝ), Tendsto δ atTop (𝓝[>] 0) →
    (∀ n, |p-y n| ≤ 2*δ n) →
    ∃ z : ℕ → ℝ, (∀ n, z n ∈ S) ∧ Tendsto (fun n => (z n-y n)/δ n) atTop (𝓝 0)

theorem density_away (q : ℝ) {S : Set ℝ} (hS : volume S ≠ 0) :
    ∃ p : ℝ, Irrational p ∧ p ≠ q ∧ Thick S p := by
  have hn : (volume.restrict S : Measure ℝ) ≠ 0 := mt Measure.restrict_eq_zero.mp hS
  have : NeZero (volume.restrict S : Measure ℝ) := ⟨hn⟩
  have ha : ∀ᵐ p : ℝ ∂volume.restrict S, Irrational p :=
    ae_restrict_of_ae (ae_iff.mpr (by
      simp only [Irrational,not_not]
      exact (countable_range ((↑) : ℚ → ℝ)).measure_zero _))
  have hd := ae_all_iff.mpr (fun k : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0} volume S k)
  have hb : ∀ᵐ p : ℝ ∂volume.restrict S, p ≠ q :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  obtain ⟨p,hp,hne,h⟩ := (ha.and (hb.and hd)).exists
  refine ⟨p,hp,hne,?_⟩
  intro y δ ht hδ
  have hpos := (tendsto_nhdsWithin_iff.mp ht).2
  obtain ⟨b,hb⟩ := nonempty_of_measure_ne_zero hS
  have search (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∃ z ∈ S, |z-y n| ≤ ε*δ n := by
    obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
    have hε := (div_lt_iff₀ he).mp hk
    have H := h k y (fun n => ε*δ n)
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        (tendsto_nhdsWithin_iff.mp ht).1.const_mul ε, hpos.mono fun _ h => mul_pos he h⟩)
      (by
        filter_upwards [hpos] with n hn
        rw [mem_closedBall,Real.dist_eq]
        exact (hδ n).trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hε.le (show 0 < δ n from hn).le))
    filter_upwards [H.eventually_ne (one_ne_zero : (1:ℝ≥0∞) ≠ 0)] with n hn
    obtain ⟨z,hz,hz'⟩ := nonempty_of_measure_ne_zero
      (show volume (S ∩ closedBall (y n) (ε*δ n)) ≠ 0 from fun e => hn (by rw [e,ENNReal.zero_div]))
    exact ⟨z,hz,by simpa only [Metric.mem_closedBall,Real.dist_eq] using hz'⟩
  have hs (n : ℕ) : ∃ z ∈ S, ∀ w ∈ S,
      |z-y n| < |w-y n| + δ n/((n:ℝ)+1) ∨ δ n ≤ 0 := by
    by_cases hn : 0 < δ n
    · let A := (fun z : ℝ => |z-y n|) '' S
      have hA : A.Nonempty := ⟨_,b,hb,rfl⟩
      have hL : BddBelow A := ⟨0,by rintro _ ⟨z,_,rfl⟩; exact abs_nonneg _⟩
      obtain ⟨_,⟨z,hz,rfl⟩,he⟩ := exists_lt_of_csInf_lt hA
        (lt_add_of_pos_right (sInf A) (show 0 < δ n/((n:ℝ)+1) by positivity))
      exact ⟨z,hz,fun w hw => Or.inl (he.trans_le (add_le_add_left
        (csInf_le hL (show |w-y n| ∈ A from ⟨w,hw,rfl⟩)) _))⟩
    · exact ⟨b,hb,fun _ _ => Or.inr (not_lt.mp hn)⟩
  choose z hz hz' using hs
  refine ⟨z,hz,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have hr := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he))
  filter_upwards [search (ε/2) (half_pos he),hpos,hr] with n hw hn h₁
  obtain ⟨w,hw,h₂⟩ := hw
  change 0 < δ n at hn
  have h₃ := (hz' n w hw).resolve_right (not_le.mpr hn)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn,div_lt_iff₀ hn]
  have h₄ := mul_lt_mul_of_pos_left h₁ hn
  rw [←mul_div_assoc,mul_one] at h₄
  linarith

theorem density_point {S : Set ℝ} (hS : volume S ≠ 0) :
    ∃ p : ℝ, Irrational p ∧ Thick S p := by
  obtain ⟨p,hp,_,h⟩ := density_away 0 hS
  exact ⟨p,hp,h⟩

end Bianchi51
