module
public import Bianchi32.OccPick
public import Bianchi32.OccUniform

@[expose] public section
noncomputable section
namespace Repeated.Horizon
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Occ
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

/-! Take T = 1024^j and z = (1/2)^j in the occupation estimate.
The exception costs are summable, and z^5 T = 32^j = √T. -/

def Deep (x : Vec) (j : ℕ) : Prop :=
  ∃ s ∈ Icc ((1024:ℝ)^j) (11/10*1024^j), 32^j ≤ ll (orbit x s)

def Sampled (x : Vec) : Prop := ∀ᶠ j in atTop, Deep x j

def Slow (x : Vec) : Prop :=
   ∀ᶠ n : ℕ in atTop, Sclock x n < 3 * Real.log (2+n:ℝ)

variable {O : Set Data} (W : Window O)

private def missed (j : ℕ) : Set Vec :=
  {x | 2*W.C ≤ (1024:ℝ)^j ∧ x ∈ W.D ∧ ¬Deep x j}

theorem sampled_window : ∀ᵐ x ∂μ, x ∈ W.D → Sampled x := by
  obtain ⟨B,hB,H⟩ := pick_time W
  have hb (j : ℕ) : μ (missed W j) ≤ ENNReal.ofReal (B*(1/2)^j) := by
    by_cases h : 2*W.C ≤ (1024:ℝ)^j
    · have he : ((1/2:ℝ)^j)^5*1024^j = 32^j := by
        rw [←pow_mul,Nat.mul_comm,pow_mul,←mul_pow]
        norm_num
      have hz : 1 ≤ ((1/2:ℝ)^j)^5*1024^j := he.symm ▸ one_le_pow₀ (by norm_num)
      obtain ⟨s,b,hs,hb,hm,hu⟩ := H _ _ h (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hz ∅ (by simp)
      refine le_trans (measure_mono ?_) ((ofReal_measureReal (W.finite_sub hb)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hm))
      intro x hx
      by_contra hn
      have hd : 32^j ≤ uu (orbit x s) := by
        rw [← he]
        exact (hu x hx.2.1 hn).2.2.1 .frame3
      have hp := sector (W.sector hx.2.1) s
      exact hx.2.2 ⟨s,hs,hd.trans (sub_nonneg.mp
        (walls_nonneg hp.1 hp.2.2 hp.2.1).2.2)⟩
    · have hempty : missed W j = ∅ := eq_empty_of_forall_notMem fun _ hx => h hx.1
      simp [hempty]
  have hs : Summable (fun j : ℕ => B*(1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  filter_upwards [ae_eventually_notMem
    ((tsum_le_tsum (Pi.le_def.mpr hb)).trans_lt hs.tsum_ofReal_lt_top).ne] with x hx hd
  filter_upwards [hx,(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<1024)).eventually
    (eventually_ge_atTop (2*W.C))] with j hj ht
  exact by_contra fun hn => hj ⟨ht,hd,hn⟩

/- The compact exhaustion follows the one in Bianchi32.MeasureSeparation.
Keep the integer clock estimate at the same time as the sample property. -/
theorem sampled_compact {D : Set Vec} (hc : IsCompact D) (hd : D ⊆ positiveData) :
    ∀ᵐ x ∂μ, x ∈ D → Slow x ∧ Sampled x := by
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (cont_total hd 0)
  let C := |L| + 8
  have hC : 8 ≤ C := by unfold C; linarith [abs_nonneg L]
  have h0 (x) (hx : x ∈ D) : total (orbit x 0) ≤ C := by
    have h := hL _ hx
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith [le_abs_self L,le_abs_self (total (orbit x 0))]
  have hf : μ D < ∞ := by
    refine (total_box (B := C) (M := C) (by linarith) (by linarith) ?_).trans_lt
      ENNReal.ofReal_lt_top
    intro x hx
    have ht := h0 x hx
    have hy := (log_bounds (sector (hd hx) _) ht).2.2.2.2
    rw [orbit_zero] at ht hy
    exact ⟨hd hx,ht,by linarith⟩
  have hu (n : ℕ) : ∀ᵐ x ∂μ, x ∈ selected D (C+n) → Sampled x := by
    by_cases h : 0 < μ (selected D (C+n))
    · have hsub : selected D (C+n) ⊆ D := fun _ h => h.1
      exact sampled_window (O := univ) ⟨selected D (C+n), C+n, compact_selected hd hc _,
        fun x hx => ⟨⟨x,hd hx.1⟩,mem_univ _,rfl⟩,h,
        (measure_mono hsub).trans_lt hf, by linarith [Nat.cast_nonneg (α := ℝ) n],
        fun x hx => (h0 x hx.1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)),
        fun _ hx t ht => (hx.2 t ht).1,fun _ hx t ht => (hx.2 t ht).2⟩
    · exact ae_iff.mpr (measure_mono_null (fun x hx => by
        by_contra hm
        exact hx (fun h => False.elim (hm h))) (nonpos_iff_eq_zero.mp (not_lt.mp h)))
  filter_upwards [ae_all_iff.mpr hu,ae_control hd hC hc.measurableSet h0] with x h ha hx
  obtain ⟨hclock,htiny⟩ := ha hx
  obtain ⟨B,hB⟩ := escape_bound (hd hx) hclock
  obtain ⟨E,_,hE⟩ := support_growth ⟨x,hd hx⟩ htiny
  obtain ⟨n,hn⟩ := exists_nat_gt (max B E)
  obtain ⟨hb,he⟩ := max_lt_iff.mp hn
  refine ⟨hclock,h n ⟨hx,fun t ht => ⟨?_,?_⟩⟩⟩
  · linarith [hB t ht]
  · exact (hE t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem sampled_ae : ∀ᵐ x ∂volume, x ∈ positiveData → Slow x ∧ Sampled x := by
  let : LocallyCompactSpace Data := data_open.locallyCompactSpace
  have hh (n : ℕ) := sampled_compact
    ((isCompact_compactCovering Data n).image (continuous_subtype_val (p := (· ∈ positiveData))))
    (by rintro x ⟨d,_,rfl⟩; exact d.property)
  have he : ∀ᵐ x ∂μ, x ∈ positiveData → Slow x ∧ Sampled x := by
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

end Repeated.Horizon
