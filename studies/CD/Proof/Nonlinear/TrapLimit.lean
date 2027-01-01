module
public import Nonlinear.TrapInterval

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

private theorem decay {f : ℝ → ℝ} {a M : ℝ} (ha : a < 0)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t ∧ f t ≤ M * Real.exp (a*t)) :
    Tendsto f atTop (𝓝 0) := by
  have he : Tendsto (fun t => M * Real.exp (a*t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)).const_mul M
  refine squeeze_zero' ?_ ?_ he
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (h t ht).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (h t ht).2

private theorem of_square {f : ℝ → ℝ}
    (h : Tendsto (fun t => f t ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h.sqrt

theorem limit_sharp {d : Data} {δ : ℝ} (hs : δ ≤ 1 / 5)
    (h : ∀ t : ℝ, 0 ≤ t → Band δ (orbit d.val t)) :
    Tendsto (orbit d.val) atTop (𝓝 sharp) := by
  let q := orbit d.val
  have hi (t : ℝ) (s : ℝ) (hst : s ∈ Ioo 0 t) : Band δ (q s) := h s hst.1.le
  have hB : Tendsto (fun t => Bsq (q t)) atTop (𝓝 0) :=
    decay (by norm_num : (-1/3 : ℝ) < 0) fun t ht =>
      ⟨(Bsq_pos (Free.sector d t).2.1).le,estimate_B hs ht (hi t)⟩
  have hr : Tendsto (fun t => q t 2 ^ 2) atTop (𝓝 0) :=
    decay (by norm_num : (-2 : ℝ) < 0) fun t ht =>
      ⟨sq_nonneg _,estimate_r hs ht (hi t)⟩
  have he : 0 < ee (q 0) :=
    div_pos (pow_pos (Free.sector d 0).2.1 2) (Bsq_pos (Free.sector d 0).2.1)
  have hH : Tendsto (fun t => hh (q t) ^ 2) atTop (𝓝 0) :=
    decay (by linarith : -2 * ee (q 0) < 0) fun t ht =>
      ⟨sq_nonneg _,estimate_H hs ht (hi t)⟩
  have hS : Tendsto (fun t => ss (q t) ^ 2) atTop (𝓝 0) := by
    have hc := hH.const_mul ((21/20 : ℝ)^2)
    rw [mul_zero] at hc
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hc
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨hl,hu⟩ := range_ratio hs (Free.sector d t) (h t ht)
    rw [← ratio_mul (h t ht).1.1,mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have hn : Tendsto (fun t => q t 4 ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => sq_nonneg _) ?_ hS
    filter_upwards with t
    rw [← s_norm (Free.sector d t).2.1]
    exact mul_le_of_le_one_right (sq_nonneg _) (Growth.e_le (Free.sector d t).2.1)
  have hb : Tendsto (fun t => q t 3 ^ 2) atTop (𝓝 0) := by
    exact squeeze_zero (fun t => sq_nonneg _) (fun t => le_add_of_nonneg_right (sq_nonneg _)) hB
  have ha : Tendsto (fun t => q t 5 ^ 2) atTop (𝓝 0) := by
    exact squeeze_zero (fun t => sq_nonneg _) (fun t => le_add_of_nonneg_left (sq_nonneg _)) hB
  have hx : Tendsto (fun t => q t 0) atTop (𝓝 0) := by
    have hh := (((of_square hS).const_mul 2).mul (of_square hH)).neg
    rw [mul_zero,neg_zero] at hh
    exact hh.congr fun t => neg_eq_iff_eq_neg.mpr
      (mixed (Free.sector d t).1 (Free.sector d t).2.1)
  have hZ : Tendsto (fun t => zz (q t) ^ 2) atTop (𝓝 3) := by
    have hc := ((((hS.add hB).add hr).const_sub 1).const_mul 3)
    norm_num only [zero_add, sub_zero, mul_one] at hc
    exact hc.congr fun t => by
      have e := sphere (Free.sector d t).1 (Free.sector d t).2.1
      unfold q
      linarith
  have hz : Tendsto (fun t => q t 1) atTop (𝓝 (Real.sqrt 3)) := by
    have hc := hZ.sqrt.sub (hx.div_const 2)
    rw [zero_div,sub_zero] at hc
    apply hc.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hp : 0 ≤ zz (q t) := by
      unfold q
      linarith [(h t ht).1.2.2.1, Bsq_pos (Free.sector d t).2.1]
    rw [Real.sqrt_sq hp]
    unfold zz
    ring
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact hx
  · exact hz
  · exact of_square hr
  · exact of_square hb
  · exact of_square hn
  · exact of_square ha

end Nonlinear.Trap
