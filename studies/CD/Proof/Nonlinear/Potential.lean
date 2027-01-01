module

public import Repeated.Late

/-! The exact potential for the exceptional VI Killing field in the twist kernel.
Its squared modulus contracts after multiplication by the occupation clock factor. -/

@[expose] public section

noncomputable section

namespace Nonlinear

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter
open scoped Topology

variable (x : Bianchi32.Data)

def seedHeight (t : ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, -2 * (1 + orbit x u 0))

def seedTwist (t : ℝ) : ℝ :=
  -(Real.sqrt 3 / 2) * seedHeight x t * orbit x t 3 / orbit x t 5

theorem seedHeight_pos (t : ℝ) : 0 < seedHeight x t := Real.exp_pos _

@[simp] theorem seedHeight_zero : seedHeight x 0 = 1 := by simp [seedHeight]

theorem seedHeight_deriv (t : ℝ) :
    HasDerivAt (seedHeight x) (-2 * (1 + orbit x t 0) * seedHeight x t) t := by
  have hc : Continuous (fun u => -2 * (1 + orbit x u 0)) :=
    continuous_const.mul (continuous_const.add ((continuous_apply _).comp (orbit_path x).cont))
  apply (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.exp.congr_deriv
  unfold seedHeight
  ring

theorem seedTwist_deriv (t : ℝ) :
    HasDerivAt (seedTwist x) (2 * Real.sqrt 3 * seedHeight x t * orbit x t 4) t := by
  have ha := a_pos (orbit_path x) (orbit_pos x) t
  have db := (orbit_path x).at_i t 3
  have da := (orbit_path x).at_i t 5
  apply ((((seedHeight_deriv x t).const_mul (-(Real.sqrt 3 / 2))).mul db).div da ha.ne').congr_deriv
  simp [field]
  field_simp
  ring

/-- The derivative of the squared modulus uses the Codazzi constraint. -/
theorem seed_energy_deriv (t : ℝ) :
    HasDerivAt (fun s => seedTwist x s ^ 2 + seedHeight x s ^ 2)
      (-(4 + orbit x t 0) * seedHeight x t ^ 2) t := by
  apply (((seedTwist_deriv x t).pow 2).add ((seedHeight_deriv x t).pow 2)).congr_deriv
  have ha := a_pos (orbit_path x) (orbit_pos x) t
  have hj := ((orbit_path x).stays t).2
  unfold codazzi at hj
  have hj' : orbit x t 0 = -2 * orbit x t 3 * orbit x t 4 / orbit x t 5 := by
    exact (eq_div_iff ha.ne').mpr (by linarith)
  simp only [seedTwist, Nat.cast_ofNat, Nat.reduceSub, pow_one, hj']
  field_simp
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

private theorem radial_ratio {q : State} (h : q ∈ space) (ha : 0 < q 5) :
    radial q * (1 + 3 / 4 * (q 3 / q 5)^2) ≤ 1 := by
  have hg := h.1
  have hj := h.2
  unfold gauss at hg
  unfold codazzi at hj
  have hx : q 0 = -2 * q 3 * q 4 / q 5 := (eq_div_iff ha.ne').mpr (by linarith)
  have he : radial q * (1 + (q 3 / q 5)^2) = radial q + q 3 ^ 2 + q 0 ^ 2 / 4 := by
    rw [hx, radial]
    field_simp
    ring
  refine le_trans (mul_le_mul_of_nonneg_left
    (show 1 + 3 / 4 * (q 3 / q 5)^2 ≤ 1 + (q 3 / q 5)^2 by
      linarith [sq_nonneg (q 3 / q 5)]) (show 0 ≤ radial q by unfold radial; positivity)) ?_
  rw [he, radial]
  nlinarith only [hg, sq_nonneg (q 2), sq_nonneg (q 0 + 2 * q 1)]

theorem seed_energy_rate (t : ℝ) :
    2 * radial (orbit x t) * (seedTwist x t ^ 2 + seedHeight x t ^ 2) ≤
      (4 + orbit x t 0) * seedHeight x t ^ 2 := by
  have ha := a_pos (orbit_path x) (orbit_pos x) t
  have hs := (orbit_path x).stays t
  have hr := radial_ratio hs ha
  have hx := (abs_le.mp (BianchiPast.coord _ hs 0)).1
  have he : seedTwist x t ^ 2 + seedHeight x t ^ 2 =
      (1 + 3 / 4 * (orbit x t 3 / orbit x t 5)^2) * seedHeight x t ^ 2 := by
    simp only [seedTwist, div_pow, mul_pow, neg_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    ring
  rw [he, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hr, hx]) (sq_nonneg _)

/-- The clock-weighted squared potential decreases along the whole orbit. -/
theorem seed_energy_mono :
    Antitone (fun t => (seedTwist x t ^ 2 + seedHeight x t ^ 2) * Real.exp (Sclock x t)) := by
  intro s t hst
  apply neg_le_neg_iff.mp
  refine Growth.mono_of_rate (g := fun u =>
    -((seedTwist x u ^ 2 + seedHeight x u ^ 2) * Real.exp (Sclock x u))) hst ?_
  intro u _
  refine ⟨_, ((seed_energy_deriv x u).mul (derivSclock x u).exp).neg, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right (seed_energy_rate x u) (Real.exp_pos (Sclock x u)).le]

theorem seed_energy_bound {t : ℝ} (ht : 0 ≤ t) :
    (seedTwist x t ^ 2 + seedHeight x t ^ 2) * Real.exp (Sclock x t) ≤
      seedTwist x 0 ^ 2 + seedHeight x 0 ^ 2 := by
  simpa only [Sclock_zero, Real.exp_zero, mul_one] using seed_energy_mono x ht

theorem seed_decay {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (seedTwist x t ^ 2 + seedHeight x t ^ 2) ≤
      Real.sqrt (seedTwist x 0 ^ 2 + seedHeight x 0 ^ 2) * Real.exp (-Sclock x t / 2) := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
    show (↑(2:ℕ) : ℝ) * (-Sclock x t / 2) = -Sclock x t by push_cast; ring,
    Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr (seed_energy_bound x ht)

/-- This applies also to observations at selected late times. -/
theorem seed_limits_along {α : Type*} {l : Filter α} {T : α → ℝ}
    (ht : Tendsto T l atTop) (hs : Tendsto (fun i => Sclock x (T i)) l atTop) :
    Tendsto (fun i => seedTwist x (T i)) l (𝓝 0) ∧
    Tendsto (fun i => seedHeight x (T i)) l (𝓝 0) := by
  have hc : Tendsto (fun i => Real.exp (-Sclock x (T i) / 2)) l (𝓝 0) := by
    simp_rw [neg_div]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hs.atTop_div_const (by norm_num : (0:ℝ) < 2))
  have hb : Tendsto (fun i => Real.sqrt (seedTwist x 0 ^ 2 + seedHeight x 0 ^ 2) *
      Real.exp (-Sclock x (T i) / 2)) l (𝓝 0) := by
    simpa only [mul_zero] using hc.const_mul (Real.sqrt (seedTwist x 0 ^ 2 + seedHeight x 0 ^ 2))
  constructor
  · apply squeeze_zero_norm' _ hb
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
    rw [Real.norm_eq_abs]
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (seed_decay x hi)
    rw [sq_abs]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply squeeze_zero_norm' _ hb
    filter_upwards [ht.eventually (eventually_ge_atTop 0)] with i hi
    rw [Real.norm_eq_abs]
    refine le_trans (Real.le_sqrt_of_sq_le ?_) (seed_decay x hi)
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem seed_limits (hs : Tendsto (Sclock x) atTop atTop) :
    Tendsto (seedTwist x) atTop (𝓝 0) ∧ Tendsto (seedHeight x) atTop (𝓝 0) :=
  seed_limits_along x (T := id) tendsto_id hs

end Nonlinear
