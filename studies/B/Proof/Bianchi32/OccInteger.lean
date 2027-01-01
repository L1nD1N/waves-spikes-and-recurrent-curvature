module
public import Bianchi32.OccBoxes
public import Bianchi32.VolumeFlow
public import Bianchi32.Growth

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

def high (D : Set Vec) (n : ℕ) :=
  D ∩ {x | 3 * Real.log (2+n:ℝ) ≤ Sclock x n}

def narrow (D : Set Vec) (n : ℕ) :=
  D ∩ {x | |yy (orbit x n)| ≤ ((2+n:ℝ)^5)⁻¹}

lemma y_cont (t : ℝ) : Continuous (fun x => yy (orbit x t)) := by
  have hc : Continuous (fun x => flow t x 1) := (continuous_apply _).comp (continuous_flow t)
  exact Real.continuous_arsinh.comp hc

lemma image_total {D : Set Vec} {C : ℝ} (hd : D ⊆ positiveData) (hc : 8 ≤ C)
    (hD : ∀ x ∈ D, total (orbit x 0) ≤ C) (n : ℕ) {y : Vec} (hy : y ∈ D) :
    flow n y ∈ positiveData ∧ total (stateOf (flow n y)) ≤ C*(2+n) ∧
      |yy (stateOf (flow n y))| ≤ C*(2+n) := by
  rw [stateOf_flow]
  have h := (clock_bounds (hd hy) (Nat.cast_nonneg n)).2
  have hp := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)
  have he : total (orbit y n) ≤ C*(2+n) := by linarith [hD y hy]
  refine ⟨flow_positive _ (hd hy),he,?_⟩
  have h' := (log_bounds (sector (hd hy) _) he).2.2.2.2
  linarith [Nat.cast_nonneg (α := ℝ) n]

def boxConst (C : ℝ) := 4 * √3 * π * C^3

theorem high_bound {D : Set Vec} {C : ℝ} (hd : D ⊆ positiveData) (hc : 8 ≤ C)
    (hs : MeasurableSet D) (hD : ∀ x ∈ D, total (orbit x 0) ≤ C) (n : ℕ) :
    μ (high D n) ≤ ENNReal.ofReal (boxConst C * (1 / (2+n:ℝ)^3)) := by
  have he : MeasurableSet (high D n) :=
    hs.inter (isClosed_le continuous_const (continuous_Sclock _)).measurableSet
  have hp : 0 < C := by linarith
  have hu : 0 < (2+n:ℝ) := by positivity
  have h : ∀ y ∈ high D n, (2+n:ℝ)^6 ≤ Real.exp (2*Sclock y n) := by
    intro y hy
    have hb : 3 * Real.log (2+n:ℝ) ≤ Sclock y n := hy.2
    calc
      _ = Real.exp (6 * Real.log (2+n:ℝ)) := by
        simpa [Real.exp_log hu] using (Real.exp_nat_mul (Real.log (2+n:ℝ)) 6).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hb])
  refine (μ_upper (by positivity) n he (inter_subset_left.trans hd) h).trans ?_
  have hi := total_box (A := flow n '' high D n)
    (show 0 ≤ C*(2+n:ℝ) by positivity) (show 0 ≤ C*(2+n:ℝ) by positivity) (by
      rintro _ ⟨y,hy,rfl⟩
      exact image_total hd hc hD n hy.1)
  apply (mul_le_mul_right hi _).trans_eq
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold boxConst
  field_simp

theorem narrow_bound {D : Set Vec} {C : ℝ} (hd : D ⊆ positiveData) (hc : 8 ≤ C)
    (hs : MeasurableSet D) (hD : ∀ x ∈ D, total (orbit x 0) ≤ C) (n : ℕ) :
    μ (narrow D n) ≤ ENNReal.ofReal (boxConst C * (1 / (2+n:ℝ)^3)) := by
  have he : MeasurableSet (narrow D n) :=
    hs.inter (isClosed_le (y_cont _).abs continuous_const).measurableSet
  have hp : 0 < C := by linarith
  have hu : 0 < (2+n:ℝ) := by positivity
  have h : ∀ y ∈ narrow D n, 1 ≤ Real.exp (2*Sclock y n) :=
    fun y _ => Real.one_le_exp_iff.mpr (by linarith [S_nonneg y (Nat.cast_nonneg n)])
  have hlo := μ_lower n he (inter_subset_left.trans hd) h
  rw [ENNReal.ofReal_one,one_mul] at hlo
  have hi := total_box (A := flow n '' narrow D n)
    (show 0 ≤ C*(2+n:ℝ) by positivity) (show 0 ≤ ((2+n:ℝ)^5)⁻¹ by positivity) (by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨hp',ht,_⟩ := image_total hd hc hD n hy.1
      exact ⟨hp',ht,by rw [stateOf_flow]; exact hy.2⟩)
  apply (hlo.trans hi).trans
  apply ENNReal.ofReal_le_ofReal
  unfold boxConst
  field_simp
  nlinarith

theorem ae_control {D : Set Vec} {C : ℝ} (hd : D ⊆ positiveData) (hc : 8 ≤ C)
    (hs : MeasurableSet D) (hD : ∀ x ∈ D, total (orbit x 0) ≤ C) :
    ∀ᵐ x ∂μ, x ∈ D →
      (∀ᶠ n : ℕ in atTop, Sclock x n < 3 * Real.log (2+n:ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, ((2+n:ℝ)^5)⁻¹ ≤ |yy (orbit x n)|) := by
  have H : Summable (fun n : ℕ => boxConst C * (1 / (2+n:ℝ)^3)) := by
    apply Summable.mul_left
    simpa only [Nat.cast_add,Nat.cast_ofNat,add_comm] using
      (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  filter_upwards [ae_eventually_notMem
    ((tsum_le_tsum (Pi.le_def.mpr (high_bound hd hc hs hD))).trans_lt H.tsum_ofReal_lt_top).ne,
    ae_eventually_notMem
    ((tsum_le_tsum (Pi.le_def.mpr (narrow_bound hd hc hs hD))).trans_lt H.tsum_ofReal_lt_top).ne]
    with x h₁ h₂ hx
  exact ⟨h₁.mono fun _ h => lt_of_not_ge (fun hg => h ⟨hx,hg⟩),
    h₂.mono fun _ h => le_of_not_ge (fun hg => h ⟨hx,hg⟩)⟩

end Bianchi32.Occ
