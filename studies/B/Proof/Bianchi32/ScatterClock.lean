module
public import Bianchi32.ScatterPhase

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter.Window
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Pairwise smallness of the accumulated error in the transformed
clock. The rough exponential comparison is always multiplied by a
remote exponential, even in the term with k(t)-k(0). -/

variable {i : Wall} {d e : Data} {L H M B D t : ℝ}
variable (w : Window d i L H M B) (v : Window e i L H M B)
include w v

theorem k_est (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (30000*B) (k i (pt d t)) (k i (pt e t)) := by
  have he := (state_est i (sector d t) (sector e t) (hc t ht)).2.2.2
  exact he.root w.toScale.pos ((by norm_num : (1:ℝ) ≤ 2).trans (w.k_lower ht)) ((by norm_num : (1:ℝ) ≤ 2).trans (v.k_lower ht))
    ((k_bounds i (sector d t)).2.trans (by linarith only [w.inverse]))
    ((k_bounds i (sector e t)).2.trans (by linarith only [w.inverse])) le_rfl (hc t ht).nonneg

theorem k_drift (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (12000000000000*B^3*t*tiny H)
      (k i (pt d t)-k i (pt d 0)) (k i (pt e t)-k i (pt e 0)) := by
  have hd := (hc t ht).nonneg
  have hh := (w.k_est v hc ht).add (w.k_est v hc w.start)
  have he := hh.inv w.toScale.pos
    (by linarith only [w.k_lower ht,w.k_lower w.start])
    (by linarith only [v.k_lower ht,v.k_lower v.start])
    (C := 60000*B^3)
    (by linarith only [w.inverse,pow_le_pow_right₀ w.inverse (show 1 ≤ 3 by decide)])
    (by ring_nf; exact le_rfl) hd
  have h1 {d : Data} (u : Window d i L H M B) :
      k i (pt d t)-k i (pt d 0) = (g i (pt d t)-g i (pt d 0)) *
        (k i (pt d t)+k i (pt d 0))⁻¹ := by
    have := u.k_pos ht
    have := u.k_pos u.start
    rw [←div_eq_mul_inv,eq_div_iff (by positivity)]
    linear_combination k_sq i (sector d t) - k_sq i (sector d 0)
  rw [h1 w,h1 v]
  exact ((w.g_drift v hc ht).mul he).mono hd (by ring_nf; exact le_rfl)

theorem phase_error_est (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (10^11*B^7*tiny H) (phaseError i (pt d t)) (phaseError i (pt e t)) := by
  have hd := (hc t ht).nonneg
  have hk := (w.k_est v hc ht).inv w.toScale.pos (C := 30000*B^3)
    ((by norm_num : (1:ℝ) ≤ 2).trans (w.k_lower ht)) ((by norm_num : (1:ℝ) ≤ 2).trans (v.k_lower ht))
    (by linarith only [w.inverse,pow_le_pow_right₀ w.inverse (show 1 ≤ 3 by decide)])
    (by ring_nf; exact le_rfl) hd
  have hf := (scalar_est i hd (sector d t) (sector e t) (hc t ht).dir).2.1
  have he := (defects (sector d t) (sector e t) (w.distant_at ht)
    (v.distant_at ht) (hc t ht)).1
  have hl := log_defect (sector d t) (sector e t) (w.distant_at ht)
    (v.distant_at ht) (hc t ht) w.inverse (w.radius_lower ht) (v.radius_lower ht)
  have hh := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ w.inverse (show 3 ≤ 7 by decide)) (tiny_pos H).le
  have hu := mul_nonneg (pow_nonneg w.toScale.pos.le 7) (tiny_pos H).le
  exact ((he.add (hf.mul hl)).mul hk).mono hd (by linarith only [hh,hu])

theorem clock_error_est (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (10^15*B^7*(1+M)*tiny H)
      (clockError i (pt d 0) (pt d t)) (clockError i (pt e 0) (pt e t)) := by
  have hd := (hc t ht).nonneg
  have hb := (scalar_est i hd (sector d t) (sector e t) (hc t ht).dir).1
  have hl := log_defect (sector d t) (sector e t) (w.distant_at ht)
    (v.distant_at ht) (hc t ht) w.inverse (w.radius_lower ht) (v.radius_lower ht)
  have hk := w.k_est v hc w.start
  have ha := amplitude i (sector d 0)
  have hak := (hk.scale (alpha i)).mono hd (show |alpha i| * (30000*B) ≤ 30000*B by
    rw [abs_of_nonneg ha.1]
    exact mul_le_of_le_one_left hk.nonneg ha.2.1)
  have h1 := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ w.inverse (show 5 ≤ 7 by decide)) (tiny_pos H).le
  have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.inverse (show 3 ≤ 7 by decide))
    (mul_nonneg ht.1 (tiny_pos H).le)
  have h3 := mul_nonneg (pow_nonneg w.toScale.pos.le 7) (tiny_pos H).le
  have h4 := mul_le_mul_of_nonneg_right ht.2 h3
  have h5 := mul_nonneg w.toScale.horizon h3
  exact (((hb.mul (w.k_drift v hc ht)).add (w.phase_error_est v hc ht)).sub
    (hak.mul hl)).mono hd (by linarith only [h1,h2,h3,h4,h5])

theorem clock_drift (hc : Close D (pt d 0) (pt e 0)) (ht : t ∈ Icc 0 M) :
    Est D (tiny L) (clock d i t-clock d i 0) (clock e i t-clock e i 0) := by
  have hh := increment_est ht.1
    (fun s hs => w.clock_deriv (Icc_subset_Icc_right ht.2 hs))
    (fun s hs => v.clock_deriv (Icc_subset_Icc_right ht.2 hs))
    (fun s hs => w.clock_error_est v (rough hc) (Icc_subset_Icc_right ht.2 hs))
  refine w.toScale.absorb hc.nonneg ?_ hh
  have hm := w.toScale.horizon
  have ht' : (1+M)*t ≤ (1+M)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht.2]) (by positivity)
  have hp := ht.1
  have h := w.toScale.reserve_bound (c := 10^15) (j := 7) (by norm_num) (by norm_num)
    (by decide) (by positivity) ht'
  linarith only [h]

theorem k_change (hc : Close D (pt d 0) (pt e 0)) (ht : t ∈ Icc 0 M) :
    Est D (tiny L)
      (k i (pt d t)-k i (pt d 0)) (k i (pt e t)-k i (pt e 0)) :=
  w.toScale.absorb hc.nonneg (w.toScale.reserve_bound (by norm_num) (by norm_num)
    (by decide) ht.1 (w.toScale.short ht)) (w.k_drift v (rough hc) ht)

theorem z_change (hc : Close D (pt d 0) (pt e 0)) (ht : t ∈ Icc 0 M) :
    Est D (tiny L)
      (z i (pt d t)-z i (pt d 0)) (z i (pt e t)-z i (pt e 0)) :=
  w.toScale.absorb hc.nonneg (w.toScale.drift_reserve ht) (w.z_drift v (rough hc) ht)

end Bianchi32.Scatter.Window
