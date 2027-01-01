module
public import Bianchi32.ScatterClock

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Quantitative escape from the active wall. No initial time symmetry
or first-return assertion is needed: the output is observed at M. -/

variable {i : Wall} {d e : Data} {L H M B D t : ℝ}

theorem close_self (q : State) : Close 0 q q := ⟨fun _ => by simp, fun _ => by simp⟩

theorem primitive_lower (x : ℝ) : x - 2 ≤ primitive x := by
  have hh : Real.exp x / 2 ≤ Real.cosh x := by
    rw [Real.cosh_eq]
    linarith only [Real.exp_pos (-x)]
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num),Real.log_exp] at he
  unfold primitive
  linarith only [he, Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]

namespace Window
variable (w : Window d i L H M B)
include w

theorem phase_error_bound (ht : t ∈ Icc 0 M) : |phaseError i (pt d t)| ≤ tiny L := by
  have hh := w.toScale.reserve_bound (c := 10^11) (j := 7) (u := 1)
    (by norm_num) (by norm_num) (by decide) zero_le_one
    (one_le_pow₀ (by linarith only [w.toScale.horizon]))
  rw [mul_one] at hh
  exact (w.phase_error_est w (rough (close_self _)) ht).left.trans (hh.trans w.toScale.reserve_le)

theorem log_error_bound (ht : t ∈ Icc 0 M) : |el i (pt d t)| ≤ tiny L := by
  have hh := w.toScale.reserve_bound (c := 2000) (j := 4) (u := 1)
    (by norm_num) (by norm_num) (by decide) zero_le_one
    (one_le_pow₀ (by linarith only [w.toScale.horizon]))
  rw [mul_one] at hh
  exact (log_defect (sector d t) (sector d t) (w.distant_at ht) (w.distant_at ht)
    (close_self _) w.inverse (w.radius_lower ht) (w.radius_lower ht)).left.trans
      (hh.trans w.toScale.reserve_le)

theorem phase_speed (ht : t ∈ Icc 0 M) :
    1 ≤ B*(b i (pt d t)*k i (pt d t)+phaseError i (pt d t)) := by
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp (w.phase_error_bound ht)).1 w.toScale.pos.le
  have hk := w.k_lower ht
  have hb := (scalar_bounds i (sector d t)).1
  linarith only [hv,hk,w.toScale.small_lin,
    mul_le_mul_of_nonneg_right hb (le_trans (by norm_num) hk)]

theorem log_change (ht : t ∈ Icc 0 M) :
    |logN i (pt d t)-logN i (pt d 0)| ≤ 40*M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht.2 (by norm_num : (0:ℝ) ≤ 40))
  refine increment ht.1 (fun s hs => w.logN_deriv (Icc_subset_Icc_right ht.2 hs)) ?_
  intro s hs
  obtain ⟨hl,hu,hf,_⟩ := scalar_bounds i (sector d s)
  have he := (w.log_error_bound (Icc_subset_Icc_right ht.2 hs)).trans (tiny_le_one w.level)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hl)]
  linarith only [he,mul_le_mul hu hf (abs_nonneg _) (by norm_num)]

theorem factor_log (ht : t ∈ Icc 0 M) : -5*B ≤ Real.log (factor i (pt d t)) := by
  have hh := Real.log_nonneg (w.factor_lower ht)
  have := w.toScale.pos
  rw [Real.log_mul (by positivity) (w.factor_strict ht).ne',
    Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hh
  norm_num at hh
  linarith only [hh,w.inverse,Real.log_le_self this.le,Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)]

theorem phase_start : -L-20*B ≤ phase i (pt d 0) := by
  have hk := (k_bounds i (sector d 0)).2
  have hf := (abs_le.mp (scalar_bounds i (sector d 0)).2.2.1).1
  have hp := sub_pos.mpr (w.incident_neg.trans (w.k_pos w.start))
  rw [w.initial_phase,logN_factor (sector d 0) (w.factor_strict w.start),w.active]
  linarith only [hk,hf,w.factor_log w.start,Real.log_le_self hp.le,w.inverse]

theorem phase_end : L+80*B ≤ phase i (pt d M) := by
  have hp := w.toScale.pos
  have hm : 0 < M := lt_of_lt_of_le (by have := w.level; positivity) w.long
  have hd := fun s hs => w.phase_deriv (t := s) hs
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope (fun t => phase i (pt d t))
    (fun t => b i (pt d t)*k i (pt d t)+phaseError i (pt d t)) hm
    (HasDerivAt.continuousOn hd) (fun s hs => hd s (Ioo_subset_Icc_self hs))
  rw [sub_zero,eq_div_iff hm.ne'] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [w.long,mul_le_mul_of_nonneg_left w.phase_start hp.le,
    mul_le_mul_of_nonneg_right (w.phase_speed (Ioo_subset_Icc_self hs)) hm.le,
    congrArg (B * ·) he]

theorem phase_clear : L ≤ phase i (pt d M) := by
  linarith only [w.phase_end,w.inverse]

theorem clear : L ≤ coord i (walls (pt d M)) := by
  have h := phase_primitive (sector d M) (w.amp_pos w.stop) (w.k_pos w.stop)
  rw [logN_factor (sector d M) (w.factor_strict w.stop)] at h
  have hk := Real.log_le_self (w.k_pos w.stop).le
  linarith only [h,hk,w.phase_end,w.factor_log w.stop,w.inverse,
    (k_bounds i (sector d M)).2,primitive_lower (phase i (pt d M))]

theorem outgoing : 1 ≤ B * coord i (vel (pt d M)) := by
  have ht := (abs_le.mp (tanh_tail w.phase_clear)).1
  have hh := w.k_lower w.stop
  have h0 := w.toScale.small_sq
  have h1 := mul_le_mul_of_nonneg_right (one_le_pow₀ w.inverse (n := 2)) (tiny_pos L).le
  have ht' : 1/2 ≤ Real.tanh (phase i (pt d M)) := by
    linarith only [w.small,ht,h1]
  have hv : 1 ≤ B*f i (pt d M) := by
    rw [phase_velocity (sector d M) (w.amp_pos w.stop) (w.k_pos w.stop)]
    linarith only [hh,mul_le_mul_of_nonneg_left ht' (le_trans (by norm_num) hh)]
  have he : coord i (vel (pt d M)) = b i (pt d M)*f i (pt d M) := by
    cases i with
    | frame1 | frame3 => simp [f,b]
    | curvature =>
      rw [curvature_velocity (sector d M),b,mul_div_cancel₀ _ (width_pos (sector d M)).ne']
      simp only [coord,vel,ray]
      ring
  rw [he]
  linarith only [hv,mul_le_mul_of_nonneg_right (scalar_bounds i (sector d M)).1
    (zero_le_one.trans hv)]

end Window
end Bianchi32.Scatter
