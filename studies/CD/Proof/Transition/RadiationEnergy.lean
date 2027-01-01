module
public import Transition.RadiationBase
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Radiation
open Real

/-! For z = exp(−t), the energy below is the sum of squares of √z v
and its ordinary z-derivative. Its relative variation is integrable
towards t = −∞. We use explicit integrating factors, avoiding division
by the energy at zeros. -/

variable {m t : ℝ} {j : ℝ → Shear.Jet}

def energy (j : ℝ → Shear.Jet) (t : ℝ) :=
  exp (-t) * (j t).val ^ 2 + ((j t).val / 2 - (j t).rate) ^ 2 / exp (-t)

def energyRate (m : ℝ) (j : ℝ → Shear.Jet) (t : ℝ) :=
  -(m^2 - 1/4) / exp (-t) * (2 * (j t).val * ((j t).val / 2 - (j t).rate))

theorem energy_nonneg (j : ℝ → Shear.Jet) (t : ℝ) : 0 ≤ energy j t := by
  unfold energy
  positivity

theorem energy_deriv (hj : Wall.JetAt (m^2 - exp (-t)^2) j t) :
    HasDerivAt (energy j) (energyRate m j t) t := by
  have hz : HasDerivAt (fun s => exp (-s)) (-exp (-t)) t := by
    simpa using! (hasDerivAt_id' t).neg.exp
  have hr := (hj.1.div_const 2).sub hj.2
  convert! (hz.mul (hj.1.pow 2)).add ((hr.pow 2).div hz (exp_pos _).ne') using 1
  simp only [energyRate,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

private theorem product_bound (v r : ℝ) {z : ℝ} (hz : 0 < z) :
    |2*v*r| ≤ z*v^2 + r^2/z := by
  apply abs_le.mpr
  constructor
  · field_simp
    nlinarith [sq_nonneg (z*v+r)]
  · field_simp
    nlinarith [sq_nonneg (z*v-r)]

theorem energyRate_bound (m : ℝ) (j : ℝ → Shear.Jet) (t : ℝ) :
    |energyRate m j t| ≤ |m^2 - 1/4| / exp (-t) * energy j t := by
  rw [energyRate,abs_mul,abs_div,abs_neg,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (product_bound _ _ (exp_pos _)) (by positivity)

private theorem integrating_factor (m t : ℝ) :
    HasDerivAt (fun s => exp (m / exp (-s))) (exp (m / exp (-t)) * (m / exp (-t))) t := by
  have he : (fun s => exp (m / exp (-s))) = (fun s => exp (m * exp s)) := by
    funext s
    rw [exp_neg,div_inv_eq_mul]
  rw [he,exp_neg,div_inv_eq_mul]
  exact ((hasDerivAt_exp t).const_mul m).exp

theorem weighted_monotone (hj : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) j t) :
    Monotone (fun t => exp (|m^2 - 1/4| / exp (-t)) * energy j t) := by
  have hd (t : ℝ) := (integrating_factor |m^2 - 1/4| t).mul (energy_deriv (hj t))
  apply monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv,mul_assoc,← mul_add]
  apply mul_nonneg (exp_pos _).le
  rw [add_comm]
  exact neg_le_iff_add_nonneg.mp (abs_le.mp (energyRate_bound m j t)).1

theorem energy_bound (hj : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) j t) (ht : t ≤ 0) :
    energy j t ≤ exp |m^2 - 1/4| * energy j 0 := by
  have hm := weighted_monotone hj ht
  simp only [neg_zero,exp_zero,div_one] at hm
  exact le_trans (le_mul_of_one_le_left (energy_nonneg _ _) (one_le_exp (by positivity))) hm

theorem energy_coordinates (j : ℝ → Shear.Jet) (t : ℝ) :
    (√(exp (-t)) * (j t).val) ^ 2 +
      (((j t).val/2 - (j t).rate) / √(exp (-t))) ^ 2 = energy j t := by
  rw [mul_pow,div_pow,sq_sqrt (exp_pos _).le,energy]

/-- At every z ≥ 1 the two normalized coordinates are bounded in
terms of the energy at z = 1, with no phase assumption. -/
theorem weighted_bounds (hj : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) j t)
    {z : ℝ} (hz : 1 ≤ z) :
    |√z * (j (-log z)).val| ≤ √(exp |m^2 - 1/4| * energy j 0) ∧
    |(j (-log z)).rate / √z| ≤ 2 * √(exp |m^2 - 1/4| * energy j 0) := by
  have hp := lt_of_lt_of_le zero_lt_one hz
  have he := (energy_coordinates j (-log z)).le.trans
    (energy_bound hj (neg_nonpos.mpr (log_nonneg hz)))
  rw [neg_neg,exp_log hp] at he
  have ha := abs_le_sqrt (le_trans (le_add_of_nonneg_right (sq_nonneg _)) he)
  have hb := abs_le_sqrt (le_trans (le_add_of_nonneg_left (sq_nonneg _)) he)
  refine ⟨ha,?_⟩
  have hc : |(j (-log z)).val / 2 / √z| ≤ |√z * (j (-log z)).val| := by
    rw [abs_div,abs_div,abs_mul,abs_of_pos (sqrt_pos_of_pos hp),abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply (div_le_iff₀ (sqrt_pos_of_pos hp)).mpr
    rw [mul_right_comm,Real.mul_self_sqrt hp.le]
    exact (half_le_self (abs_nonneg _)).trans (le_mul_of_one_le_left (abs_nonneg _) hz)
  rw [sub_div] at hb
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hc.trans ha)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem oscillatory (hj : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) j t) :
    Shear.Oscillatory (fun z => j (-log z)) := by
  constructor
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨√(exp |m^2 - 1/4| * energy j 0),?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with z hz
    simpa only [Real.norm_eq_abs,abs_one,mul_one] using (weighted_bounds hj hz).1
  · apply Asymptotics.isBigO_iff.mpr
    refine ⟨2 * √(exp |m^2 - 1/4| * energy j 0),?_⟩
    filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with z hz
    simpa only [Real.norm_eq_abs,abs_one,mul_one] using (weighted_bounds hj hz).2

theorem oscillatory_zero (hj : ∀ t, Wall.JetAt (-(exp (-t))^2) j t) :
    Shear.Oscillatory (fun z => j (-log z)) := by
  apply oscillatory (m := 0)
  simpa using hj

end Transition.Radiation
