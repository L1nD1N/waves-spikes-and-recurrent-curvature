module
public import Transition.BackgroundField
public import Transition.WallProfile

@[expose] public section
noncomputable section
namespace Transition.Background
open Real Set Metric
open scoped NNReal

open Tilt Wall

/-! Exact real Taub reference with zero tilt and zero twist.
The last coordinate is an arbitrary constant on this reference. -/

def taub (m t : ℝ) : Vec ℝ := ![-m * taubT m t,0,0,m * taubS m t]
def model (m d t : ℝ) : Point := reference (taub m t) d

theorem taub_norm (m t : ℝ) : ‖taub m t‖ ≤ |m| := by
  have ht : |taubT m t| ≤ 1 := by
    simpa using abs_le_sqrt (show taubT m t ^ 2 ≤ 1 from
      by linarith [taub_unit m t,sq_nonneg (taubS m t)])
  have hs : |taubS m t| ≤ 1 := by
    simpa using abs_le_sqrt (show taubS m t ^ 2 ≤ 1 from
      by linarith [taub_unit m t,sq_nonneg (taubT m t)])
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  fin_cases i <;> simp [taub,Real.norm_eq_abs]
  · exact mul_le_of_le_one_right (abs_nonneg _) ht
  · exact mul_le_of_le_one_right (abs_nonneg _) hs

theorem taub_deriv (m t : ℝ) : HasDerivAt (taub m) (F (taub m t) 0) t := by
  have h := taub_profile m one_ne_zero t
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert! h.dT.const_mul (-m) using 1
    simp [F,taub]
    ring
  · simpa [F,taub] using hasDerivAt_const t (0:ℝ)
  · simpa [F,taub] using hasDerivAt_const t (0:ℝ)
  · convert! h.dS.const_mul m using 1
    simp [F,taub]
    ring

theorem field_reference (U : Vec ℝ) (d : ℝ) :
    field (reference U d) = (F U 0,0,0,0) := by
  simp [field,reference,unmix,mix]

theorem model_deriv (m d t : ℝ) :
    HasDerivAt (model m d) (field (model m d t)) t := by
  rw [model,field_reference]
  exact (taub_deriv m t).prodMk ((hasDerivAt_const t (0:ℝ)).prodMk
    ((hasDerivAt_const t (0:ℝ)).prodMk (hasDerivAt_const t d)))

/-- The uniform rate only depends on the bound for |m|. -/
def K (M : ℝ) : ℝ≥0 := (box_lipschitz M).choose
def rate (M : ℝ) : ℝ := 2*K M + 1
def error (M ε L : ℝ) : ℝ := ε * exp (rate M * L)

theorem K_spec (M : ℝ) : LipschitzOnWith (K M) field (box M) :=
  (box_lipschitz M).choose_spec

theorem rate_ge_one (M : ℝ) : 1 ≤ rate M :=
  le_add_of_nonneg_left (by positivity)

theorem exp_bound (M : ℝ) {ε L t : ℝ} (he : 0 ≤ ε) (hL : 0 ≤ L) (ht : t ≤ L) :
    ε * exp (K M * (t - -L)) ≤ error M ε L := by
  apply mul_le_mul_of_nonneg_left _ he
  rw [exp_le_exp]
  calc
    _ ≤ K M * (L - -L) := by gcongr
    _ = 2 * K M * L := by ring
    _ ≤ rate M * L := by unfold rate; gcongr; linarith

variable {m M ε L d : ℝ} {x : ℝ → Point}

/-- Comparison with the Taub orbit throughout a symmetric time window.
The ODE is needed only at points with |e| < 1, and its right derivative
suffices. The exact Grönwall exponent before uniformization is K(M)(t+L). -/
theorem track (hm : |m| ≤ M) (hd : |d| ≤ 1) (hL : 0 ≤ L)
    (hx : ContinuousOn x (Icc (-L) L))
    (dx : ∀ t ∈ Ico (-L) L, |(x t).2.1| < 1 →
      HasDerivWithinAt x (field (x t)) (Ici t) t)
    (hi : dist (x (-L)) (model m d (-L)) ≤ ε)
    (hsmall : error M ε L < 1/2) :
    ∀ t ∈ Icc (-L) L, dist (x t) (model m d t) ≤ ε * exp (K M * (t - -L)) := by
  refine tube (r := 1/2) (K_spec M) hx ?_ ?_ ?_ ?_ hi
    ((exp_bound M (dist_nonneg.trans hi) hL le_rfl).trans_lt hsmall)
  · intro t ht hnear
    apply dx t ht
    rw [model,dist_reference,max_lt_iff,max_lt_iff] at hnear
    exact hnear.2.1.trans (by norm_num)
  · exact (continuous_iff_continuousAt.mpr fun t => (model_deriv m d t).continuousAt).continuousOn
  · exact fun t _ => (model_deriv m d t).hasDerivWithinAt
  · exact fun t _ => tube_subset ((taub_norm m t).trans hm) hd

theorem uniform_track (hm : |m| ≤ M) (hd : |d| ≤ 1) (hL : 0 ≤ L)
    (hx : ContinuousOn x (Icc (-L) L))
    (dx : ∀ t ∈ Ico (-L) L, |(x t).2.1| < 1 →
      HasDerivWithinAt x (field (x t)) (Ici t) t)
    (hi : dist (x (-L)) (model m d (-L)) ≤ ε)
    (hsmall : error M ε L < 1/2) (t : ℝ) (ht : t ∈ Icc (-L) L) :
    dist (x t) (model m d t) ≤ error M ε L ∧ 3/4 ≤ 1 - (x t).2.1 ^ 2 ∧
    dist (field (x t)) (field (model m d t)) ≤ K M * error M ε L := by
  have hh := (track hm hd hL hx dx hi hsmall t ht).trans
    (exp_bound M (dist_nonneg.trans hi) hL ht.2)
  have hs := tube_subset ((taub_norm m t).trans hm) hd
  have h₁ := hs (show x t ∈ ball (reference (taub m t) d) (1/2) from hh.trans_lt hsmall)
  have h₂ := hs (mem_ball_self (by norm_num))
  exact ⟨hh,tilt_margin (box_mem.mp h₁).2.1, ((K_spec M).dist_le_mul _ h₁ _ h₂).trans
    (mul_le_mul_of_nonneg_left hh (K M).coe_nonneg)⟩

end Transition.Background
