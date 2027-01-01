module
public import Bianchi32.MeasureEvents

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

open Chamber

def separated (x : Vec) : Prop :=
  ∀ B : ℝ, ∀ᶠ t : ℝ in atTop, ¬pair B (orbit x t)

lemma wall_back (d : Data) (i : Wall) (s t : ℝ) :
    coord i (walls (orbit d.val s)) ≤ coord i (walls (orbit d.val t)) + 12 * |t-s| := by
  have h := wall_change (advance d s) i (t-s)
  rw [run_advance,run_advance,add_zero,add_sub_cancel] at h
  linarith [(abs_le.mp h).1]

theorem separated_window {O : Set Data} (W : Window O) :
    ∀ᵐ x ∂μ, x ∈ W.D → separated x := by
  have h := ae_all_iff.mpr (fun k : ℕ => pair_grid_ae W
    (show (1:ℝ) ≤ 1+k by simp))
  filter_upwards [h] with x hx hd B
  obtain ⟨k,hk⟩ := exists_nat_gt (B + 36 * W.C)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx k hd)
  filter_upwards [eventually_ge_atTop (3*W.C*N)] with t ht hp
  have hc : 0 < 3*W.C := mul_pos (by norm_num) W.Cpos
  let i := ⌊t/(3*W.C)⌋₊
  have hi : N ≤ i := Nat.le_floor ((le_div_iff₀ hc).mpr (by linarith))
  have ht0 : 0 ≤ t := (mul_nonneg hc.le (Nat.cast_nonneg N)).trans ht
  have hl := (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg ht0 hc.le))
  have hu := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (t/(3*W.C)))
  have ha : |t-grid W 0 i| ≤ 3*W.C := by
    unfold grid i
    rw [abs_le]
    constructor <;> linarith
  have H (j : Wall) := wall_back ⟨x,W.sector hd⟩ j (grid W 0 i) t
  have H' (j : Wall) (a : coord j (walls (orbit x t)) ≤ B) :
      coord j (walls (orbit x (grid W 0 i))) ≤ 1+k := by
    have e : coord j (walls (orbit x (grid W 0 i))) ≤
        coord j (walls (orbit x t)) + 12 * |t-grid W 0 i| := H j
    linarith only [e,a,ha,hk]
  exact hN i hi ⟨H' .frame1 hp.1, hp.2.imp (H' .frame3) (H' .curvature)⟩

theorem separated_compact {D : Set Vec} (hc : IsCompact D) (hd : D ⊆ positiveData) :
    ∀ᵐ x ∂μ, x ∈ D → separated x := by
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
  have hu (n : ℕ) : ∀ᵐ x ∂μ, x ∈ selected D (C+n) → separated x := by
    by_cases h : 0 < μ (selected D (C+n))
    · have hsub : selected D (C+n) ⊆ D := fun _ h => h.1
      exact separated_window (O := univ) ⟨selected D (C+n), C+n, compact_selected hd hc _,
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
  refine h n ⟨hx,fun t ht => ⟨?_,?_⟩⟩
  · linarith [hB t ht]
  · exact (hE t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem separated_ae : ∀ᵐ x ∂volume, x ∈ positiveData → separated x := by
  let : LocallyCompactSpace Data := data_open.locallyCompactSpace
  have hh (n : ℕ) := separated_compact
    ((isCompact_compactCovering Data n).image (continuous_subtype_val (p := (· ∈ positiveData))))
    (by rintro x ⟨d,_,rfl⟩; exact d.property)
  have he : ∀ᵐ x ∂μ, x ∈ positiveData → separated x := by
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

end Bianchi32.Occ
