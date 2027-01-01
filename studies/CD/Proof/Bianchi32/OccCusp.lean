module
public import Bianchi32.OccCuspAngle

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory
open scoped ENNReal Real

/-! Explicit volume estimates for a support sublevel set and for the
union of the three logarithmic wall layers. Neither estimate uses
probability normalization or time averaging. -/

variable {T R : ℝ} {x : Vec}

private theorem at_zero (hx : x ∈ positiveData) : Sector (stateOf x) :=
  ⟨(stateOf_space x).1,(stateOf_space x).2,mul_pos (weight_pos x) hx⟩

private def angleBox (T R p : ℝ) :=
  Icc (![0,0,-(4*R),p-8*π*√(R/T)] : Vec) ![8*T,3*R,4*R,p+8*π*√(R/T)]

private theorem angleBox_bound (hT : 0 < T) (hR : 1 ≤ R) (p : ℝ) :
    μ (positiveData ∩ LogVol.coords ⁻¹' angleBox T R p) ≤
      ENNReal.ofReal ((3072*√3*π)*T*R^2*√(R/T)) := by
  apply (LogVol.coords_box _ _).trans_eq
  change ENNReal.ofReal (√3) * (ENNReal.ofReal (8*T-0) * ENNReal.ofReal (3*R-0) *
    ENNReal.ofReal (4*R- -(4*R)) * ENNReal.ofReal (p+8*π*√(R/T)-(p-8*π*√(R/T)))) = _
  rw [sub_zero,sub_zero,sub_neg_eq_add,
    ←ENNReal.ofReal_mul (show 0 ≤ 8*T by positivity),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

private theorem angleBox_mem {p : ℝ} (h : Sector (stateOf x))
    (hm : mm (stateOf x) ≤ 8*T) (hu : uu (stateOf x) ≤ 3*R)
    (hy : |yy (stateOf x)| ≤ 4*R) (hp : |LogVol.angle (stateOf x)-p| ≤ 8*π*√(R/T)) :
    LogVol.coords x ∈ angleBox T R p := by
  obtain ⟨h₁,h₂,_⟩ := walls_nonneg h.1 h.2.2 h.2.1
  rw [abs_le] at hy hp
  constructor
  · intro i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact hy.1
    · exact show p-8*π*√(R/T) ≤ LogVol.angle (stateOf x) by linarith [hp.1]
  · intro i
    fin_cases i
    · exact hm
    · exact hu
    · exact hy.2
    · exact show LogVol.angle (stateOf x) ≤ p+8*π*√(R/T) by linarith [hp.2]

theorem cusp_volume :
    ∃ K : ℝ, 0 < K ∧ ∀ T R : ℝ, 0 < T → 1 ≤ R →
      μ {x : Vec | x ∈ positiveData ∧ T/2 ≤ total (stateOf x) ∧ total (stateOf x) ≤ 8*T ∧
        1 + I (stateOf x) ≤ R} ≤ ENNReal.ofReal (K*T*R^2*Real.sqrt (R/T)) := by
  refine ⟨6144*√3*π,by positivity,?_⟩
  intro T R hT hR
  let B (p : ℝ) := positiveData ∩ LogVol.coords ⁻¹' angleBox T R p
  apply le_trans _ ((measure_union_le (B (π/6)) (B (-(π/6)))).trans
    ((add_le_add (angleBox_bound hT hR _) (angleBox_bound hT hR _)).trans_eq ?_))
  · apply measure_mono
    rintro x ⟨hx,ht,ht',hs⟩
    have h := at_zero hx
    have hm := (log_bounds h ht').2.1
    obtain ⟨hu,hy,hp⟩ := cusp_concentration h hT hR ht hs
    rcases le_total 0 (LogVol.angle (stateOf x)) with ha|ha
    · rw [abs_of_nonneg ha] at hp
      exact Or.inl ⟨hx,angleBox_mem h hm hu hy hp⟩
    · rw [abs_of_nonpos ha,←neg_add',abs_neg] at hp
      exact Or.inr ⟨hx,angleBox_mem h hm hu hy (by rwa [sub_neg_eq_add])⟩
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

private def layer (T R : ℝ) (i : Wall) :=
  {x : Vec | x ∈ positiveData ∧ total (stateOf x) ≤ 8*T ∧
    coord i (walls (stateOf x)) ≤ R}

theorem thin_volume :
    ∃ K : ℝ, 0 < K ∧ ∀ T R : ℝ, 1 ≤ R → R ≤ T →
      μ {x : Vec | x ∈ positiveData ∧ total (stateOf x) ≤ 8*T ∧
        ∃ i : Wall, coord i (walls (stateOf x)) ≤ R} ≤ ENNReal.ofReal (K*T^2*R) := by
  refine ⟨832*√3*π,by positivity,?_⟩
  intro T R hR hT
  have ht : 1 ≤ T := hR.trans hT
  have h₁ : μ (layer T R .frame1) ≤ ENNReal.ofReal (√3 * (R*(8*T)*(2*(5*T))*(2*π))) := by
    refine box (by positivity) (by positivity) (by positivity) Real.pi_pos.le ?_
    rintro x ⟨hx,ht',hm⟩
    obtain ⟨_,_,_,hu,hy⟩ := log_bounds (at_zero hx) ht'
    exact ⟨hx,hm,hu,by linarith,angle_bound _⟩
  have h₂ : μ (layer T R .frame3) ≤ ENNReal.ofReal (√3 * ((8*T)*R*(2*(5*T))*(2*π))) := by
    refine box (by positivity) (by positivity) (by positivity) Real.pi_pos.le ?_
    rintro x ⟨hx,ht',hu⟩
    obtain ⟨_,hm,_,_,hy⟩ := log_bounds (at_zero hx) ht'
    exact ⟨hx,hm,hu,by linarith,angle_bound _⟩
  have h₃ : μ (layer T R .curvature) ≤ ENNReal.ofReal (√3 * ((8*T)*(8*T)*(2*(2*R))*(2*π))) := by
    refine box (by positivity) (by positivity) (by positivity) Real.pi_pos.le ?_
    rintro x ⟨hx,ht',hv⟩
    obtain ⟨_,hm,_,hu,_⟩ := log_bounds (at_zero hx) ht'
    change vv (stateOf x) ≤ R at hv
    exact ⟨hx,hm,hu,by linarith [y_abs (at_zero hx).2.1],angle_bound _⟩
  let U := layer T R .frame1 ∪ layer T R .frame3
  apply le_trans _ ((measure_union_le U (layer T R .curvature)).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_))
  · apply measure_mono
    rintro x ⟨hx,ht',i,hi⟩
    cases i
    · exact Or.inl (Or.inl ⟨hx,ht',hi⟩)
    · exact Or.inl (Or.inr ⟨hx,ht',hi⟩)
    · exact Or.inr ⟨hx,ht',hi⟩
  · rw [←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

end Bianchi32.Occ
