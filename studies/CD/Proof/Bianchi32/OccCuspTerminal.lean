module
public import Bianchi32.OccCuspCompact

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Transport
open scoped ENNReal Real

/-! The terminal normalized coordinates lead to the exact RayAt
identity, including the sign of the physical angle and both nonzero
conditions. -/

variable {a T : ℝ} {d : Data} {x : Vec} {c : Center}

theorem signed_box (hx : x ∈ positiveData) (hT : 0 < T)
    (ht : total (stateOf x) ≤ 8*T)
    (hw : ∀ i : Wall, a*T ≤ coord i (walls (stateOf x))) :
    LogVol.signedScaled T x ∈ normalizedBox a 8 := by
  let q := stateOf x
  have hs : Sector q := ⟨(stateOf_space x).1,(stateOf_space x).2,
    mul_pos (weight_pos x) hx⟩
  obtain ⟨hm,h₁,hu,h₂,_⟩ := log_bounds hs ht
  have hv : vv q ≤ 8*T := by
    change mm q + 2*ll q ≤ 8*T at ht
    unfold vv
    linarith
  have hp : |if 0 < yy q then LogVol.angle q else -LogVol.angle q| ≤ π := by
    split <;> simpa using angle_bound q
  constructor
  · intro i
    fin_cases i
    · exact (le_div_iff₀ hT).mpr (hw .frame1)
    · exact (le_div_iff₀ hT).mpr (hw .frame3)
    · exact (le_div_iff₀ hT).mpr (hw .curvature)
    · exact (abs_le.mp hp).1
  · intro i
    fin_cases i
    · exact (div_le_iff₀ hT).mpr h₁
    · exact (div_le_iff₀ hT).mpr h₂
    · exact (div_le_iff₀ hT).mpr hv
    · exact (abs_le.mp hp).2

private theorem radius_pos {q : State} (h : Sector q) (hm : 1 ≤ mm q) (hu : 1 ≤ uu q) :
    0 < ‖Complex.mk (zz q/√3) (ss q)‖ := by
  have hm' : q 2 ≤ 1/2 := by
    have hh : Real.log (q 2) ≤ -1 := by unfold mm at hm; linarith
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log h.2.2,Real.exp_neg] at he
    exact he.trans ((inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr
      (by linarith [Real.add_one_le_exp 1]))
  have hu' : Bsq q ≤ 1/3 := by
    have hh : Real.log (Bsq q) ≤ -2 := by unfold uu at hu; linarith
    have he := Real.exp_le_exp.mpr hh
    rw [Real.exp_log (Bsq_pos h.2.1),Real.exp_neg] at he
    exact he.trans ((inv_le_iff_one_le_mul₀ (Real.exp_pos 2)).mpr
      (by linarith [Real.add_one_le_exp 2]))
  apply norm_pos_iff.mpr
  intro he
  have h₁ : zz q/√3 = 0 := congrArg Complex.re he
  have h₂ : ss q = 0 := congrArg Complex.im he
  have h₃ : zz q = 0 := (div_eq_zero_iff.mp h₁).resolve_right (by positivity)
  have h₄ := sphere h.1 h.2.1
  rw [h₂,h₃] at h₄
  nlinarith [h.2.2]

theorem rayAt_signed (hT : 0 < T)
    (hw : ∀ i : Wall, 1 ≤ coord i (walls (stateOf d.val)))
    (he : centerMap c = LogVol.signedScaled T d.val) :
    RayAt d T (c 0) (c 1) (c 2) (c 3) := by
  let q := stateOf d.val
  have hs : Sector q := ⟨(stateOf_space d.val).1,(stateOf_space d.val).2,
    mul_pos (weight_pos _) d.property⟩
  have h₁ : 0 < yy q ↔ 0 < q 3 := by rw [yy,Real.arsinh_pos_iff,div_pos_iff_of_pos_right hs.2.1]
  have h₂ : q 3 ≠ 0 := by
    intro hz
    have hv : 1 ≤ vv q := hw .curvature
    have he' : Real.cosh (yy q) = Real.exp (vv q) := exp_yy hs.2.1
    have hu : 2 ≤ Real.exp (vv q) := by linarith [Real.add_one_le_exp (vv q)]
    simp [yy,hz] at he'
    linarith
  obtain ⟨hp,hl⟩ := (centerMap_eq_iff _ _).mp he
  change c 0 = (if 0 < yy q then LogVol.angle q else -LogVol.angle q) at hp
  change Transport.line (c 0) (c 1) (c 2) (c 3) = ⟨mm q/T,uu q/T,vv q/T⟩ at hl
  let z := Complex.mk (zz q/√3) (ss q)
  have hr : 0 < ‖z‖ := radius_pos hs (hw .frame1) (hw .frame3)
  have hc : ‖z‖ * Real.cos (LogVol.angle q) = zz q/√3 := Complex.norm_mul_cos_arg z
  have hsin : ‖z‖ * Real.sin (LogVol.angle q) = ss q := Complex.norm_mul_sin_arg z
  have hc' := (eq_div_iff (show √3 ≠ 0 by positivity)).mp hc
  unfold RayAt
  rw [orbit_zero]
  refine ⟨?_,h₂,‖z‖,hr,?_,?_⟩
  · rw [hl]
    change walls q = _
    simp only [walls,mulW,W.mk.injEq]
    refine ⟨?_,?_,?_⟩ <;> field_simp
  · rw [hp]
    change zz q = _
    split
    · linarith only [hc']
    · rw [Real.cos_neg]; linarith only [hc']
  · rw [hp]
    change (if 0 < q 3 then ss q else -ss q) = _
    simp only [h₁]
    split <;> simp [hsin]

theorem signed_volume (hT : 0 < T) (s : Set Vec) :
    μ ({x : Vec | x ∈ positiveData ∧ 1 ≤ vv (stateOf x)} ∩
      LogVol.signedScaled T ⁻¹' s) ≤ ENNReal.ofReal (4*√3*T^3) * volume s := by
  let U (b : Bool) := LogVol.dataSheet b ∩ LogVol.signedScaled T ⁻¹' s
  apply le_trans _ ((measure_union_le (U true) (U false)).trans
    ((add_le_add (LogVol.signedScaled_bound hT true s)
      (LogVol.signedScaled_bound hT false s)).trans_eq ?_))
  · apply measure_mono
    rintro x ⟨⟨hx,hv⟩,hs⟩
    by_cases h : 0 < yy (stateOf x)
    · exact Or.inl ⟨⟨hx,hv,by simp [h]⟩,hs⟩
    · exact Or.inr ⟨⟨hx,hv,by simp [h]⟩,hs⟩
  · rw [←add_mul,←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 2
    ring

/-- Uniform compact exclusion and exact terminal state identity on all
sufficiently high interior sections. -/
theorem terminal_centers {E : Set ℝ} (hE : E.Countable) (ha : 0 < a)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (U : Set Vec) (C : Set Center), IsOpen U ∧ volume U < ε ∧
      IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
      ∀ (T : ℝ) (d : Data), 1 ≤ a*T → total (stateOf d.val) ≤ 8*T →
        (∀ i : Wall, a*T ≤ coord i (walls (stateOf d.val))) →
        LogVol.signedScaled T d.val ∉ U →
        ∃ c ∈ C, centerMap c = LogVol.signedScaled T d.val ∧
          RayAt d T (c 0) (c 1) (c 2) (c 3) := by
  obtain ⟨U,C,ho,hv,hc,hg,hh⟩ := compact_exclusion hE ha 8 hε
  refine ⟨U,C,ho,hv,hc,hg,?_⟩
  intro T d hT ht hw hn
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hT) ha.le
  obtain ⟨c,hc',he⟩ := hh _ (signed_box d.property hp ht hw) hn
  exact ⟨c,hc',he,rayAt_signed hp (fun i => hT.trans (hw i)) he⟩

end Bianchi32.Occ
