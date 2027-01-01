module
public import Bianchi32.ScatterInitial

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! The corrected clock gives linear dependence on elapsed time. The
feedback through log cosh has Lipschitz constant at most one half, so
the phase difference is bounded without a second exponential estimate. -/

variable {i : Wall} {d e : Data} {L H M B D V t : ℝ}

def phaseLip (M B : ℝ) : ℝ := 10^7 * B^2 * (1+M)

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem k_lip (ht : t ∈ Icc 0 M) :
    |k i (pt d t)-k i (pt e t)| ≤ 100001*B*budget L D V := by
  have he := (w.k_change v h.close ht).lip.trans (h.remote L)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (w.initial_k v h).lip,
    mul_le_mul_of_nonneg_right w.inverse (h.pos L)]

theorem z_lip (ht : t ∈ Icc 0 M) :
    |z i (pt d t)-z i (pt e t)| ≤ 51*budget L D V := by
  have he := (w.z_change v h.close ht).lip.trans (h.remote L)
  have hz := (scalar_est i h.V0 (sector d 0) (sector e 0) h.dir).2.2.enlarge (h.vel L)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp hz.lip]

theorem log_lip_at (ht : t ∈ Icc 0 M) :
    |logN i (pt d t)-logN i (pt e t)| ≤
      |phase i (pt d t)-phase i (pt e t)| + 100001*B^2*budget L D V := by
  have hk := (log_lip w.toScale.pos
    ((by norm_num : (1:ℝ) ≤ 2).trans (w.k_lower ht))
    ((by norm_num : (1:ℝ) ≤ 2).trans (v.k_lower ht))).trans
      (mul_le_mul_of_nonneg_left (w.k_lip v h ht) w.toScale.pos.le)
  rw [phase_primitive (sector d t) (w.amp_pos ht) (w.k_pos ht),
    phase_primitive (sector e t) (v.amp_pos ht) (v.k_pos ht),sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (primitive_lip _ _) (hk.trans_eq (by ring)))

theorem phase_lip (ht : t ∈ Icc 0 M) :
    |phase i (pt d t)-phase i (pt e t)| ≤ phaseLip M B * budget L D V := by
  let X := phase i (pt d t)-phase i (pt e t)
  let Y := phase i (pt d 0)-phase i (pt e 0)
  let K := k i (pt d 0)-k i (pt e 0)
  let U := (logN i (pt d t)-logN i (pt e t))-(logN i (pt d 0)-logN i (pt e 0))
  let R := (clock d i t-clock d i 0)-(clock e i t-clock e i 0)
  let A := (logN i (pt e t)-logN i (pt e 0))
  let P := 100000*B*budget L D V
  have hD := h.pos L
  have hp := w.toScale.pos
  have hm := w.toScale.horizon
  have hr : |R| ≤ budget L D V := (w.clock_drift v h.close ht).lip.trans (h.remote L)
  have hu : |U| ≤ |X| + 160001*B^2*budget L D V := by
    refine (abs_sub _ _).trans ?_
    unfold X
    linarith only [w.log_lip_at v h ht,w.initial_log v h]
  obtain ⟨hl,ha,hk,hb,hb'⟩ := amplitude i (sector d 0)
  have h1 : |beta i*K*t| ≤ 3*P*M := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.1,abs_of_pos (zero_lt_one.trans_le hb)]
    have hh : |K| ≤ P := (w.initial_k v h).lip
    exact mul_le_mul (mul_le_mul hb' hh (abs_nonneg _) (by norm_num)) ht.2 ht.1
      (by unfold P; positivity)
  have h2 : |alpha i*K*A| ≤ P*(40*M) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hl]
    have hh : |K| ≤ P := (w.initial_k v h).lip
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) ha).trans hh)
      (v.log_change ht) (abs_nonneg _) (by unfold P; positivity)
  have h3 : |alpha i*k i (pt d 0)*U| ≤ 1/2*(|X| + 160001*B^2*budget L D V) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hl (w.k_pos w.start).le)]
    exact mul_le_mul hk hu (abs_nonneg _) (by norm_num)
  have he : X = Y + beta i*K*t + alpha i*K*A + alpha i*k i (pt d 0)*U + R := by
    unfold X Y K A U R clock
    ring
  have h4 : |X| ≤ |Y| + 3*P*M + P*(40*M) + 1/2*(|X| + 160001*B^2*budget L D V) +
      budget L D V := by
    conv_lhs => rw [he]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2)) h3)) hr)
  have h5 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.inverse
    (show 1 ≤ 2 by decide)) (mul_nonneg hm hD)
  have h6 := mul_le_mul_of_nonneg_right (one_le_pow₀ w.inverse (n := 2)) hD
  have h7 := mul_nonneg (sq_nonneg B) (mul_nonneg hm hD)
  unfold P Y at h4
  change |X| ≤ _
  unfold phaseLip
  linarith only [h4,h5,h6,h7,hD,w.initial_phase_lip v h]

end Window
end Bianchi32.Scatter
