module

public import Nonlinear.Potential
public import Nonlinear.TrapBase

/-! Decay of the exceptional potential at the positive shear endpoint.
Both entries of the ratio tend to zero. A backward comparison uses the
nonnegative forward growth rate of the numerator and the gap in the rates. -/

@[expose] public section

noncomputable section

namespace Nonlinear

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter
open scoped Topology

/-- A terminal condition at infinity rules out any positive initial value
for a supersolution of the scalar growth equation. -/
theorem nonpos_of_terminal_zero {c g : ℝ → ℝ} {t : ℝ} (hc : Continuous c)
    (hc0 : ∀ s ≥ t, 0 ≤ c s) (hg : Tendsto g atTop (𝓝 0))
    (hd : ∀ s ≥ t, ∃ d, HasDerivAt g d s ∧ c s * g s ≤ d) :
    g t ≤ 0 := by
  by_contra! hpos
  obtain ⟨u, hu, hsmall⟩ :=
    ((eventually_ge_atTop t).and (hg.eventually_lt_const hpos)).exists
  let w := fun s => Real.exp (∫ r in t..s, -c r)
  have wp (s : ℝ) : 0 < w s := Real.exp_pos _
  have dw (s : ℝ) : HasDerivAt w (w s * -c s) s :=
    (hc.neg.integral_hasStrictDerivAt t s).hasDerivAt.exp
  have wt : w t = 1 := by simp [w]
  have wu : w u ≤ 1 := by
    rw [← wt]
    apply neg_le_neg_iff.mp
    refine Growth.mono_of_rate (g := fun s => -w s) hu ?_
    intro s hs
    refine ⟨_, (dw s).neg, ?_⟩
    rw [mul_neg, neg_neg]
    exact mul_nonneg (wp s).le (hc0 s hs.1)
  have hmono : g t * w t ≤ g u * w u := by
    refine Growth.mono_of_rate (g := fun s => g s * w s) hu ?_
    intro s hs
    obtain ⟨d,hd',hdg⟩ := hd s hs.1
    refine ⟨_, hd'.mul (dw s), ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hdg (wp s).le]
  rw [wt, mul_one] at hmono
  exact (not_lt.mpr hmono) ((mul_lt_mul_of_pos_right hsmall (wp u)).trans_le
    (mul_le_of_le_one_right hpos.le wu))

/-- If the rates of a triangular system differ by at least one, vanishing
forcing and vanishing terminal values give a vanishing ratio. -/
theorem tendsto_ratio_of_gap {a b c p f : ℝ → ℝ} (ha : ∀ t, 0 < a t)
    (ha0 : Tendsto a atTop (𝓝 0)) (hb0 : Tendsto b atTop (𝓝 0))
    (hc : Continuous c) (hgap : ∀ᶠ t in atTop, 0 ≤ c t ∧ 1 ≤ p t)
    (hf : Tendsto f atTop (𝓝 0))
    (da : ∀ t, HasDerivAt a ((c t - p t) * a t) t)
    (db : ∀ t, HasDerivAt b (c t * b t + f t * a t) t) :
    Tendsto (fun t => b t / a t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨T,ht⟩ := eventually_atTop.1
    (hgap.and (hf.abs.eventually_lt_const (show |(0 : ℝ)| < δ by simpa using hδ)))
  filter_upwards [eventually_ge_atTop T] with t htT
  have both (r : ℝ) (hr : r = 1 ∨ r = -1) : r * b t - δ * a t ≤ 0 := by
    refine nonpos_of_terminal_zero (g := fun u => r * b u - δ * a u) hc
      (fun u hu => (ht u (htT.trans hu)).1.1) ?_ ?_
    · simpa only [mul_zero, sub_zero] using (hb0.const_mul r).sub (ha0.const_mul δ)
    · intro u hu
      obtain ⟨⟨_,hp⟩,hfu⟩ := ht u (htT.trans hu)
      refine ⟨_, ((db u).const_mul r).sub ((da u).const_mul δ), ?_⟩
      have hh : 0 ≤ r * f u + δ * p u := by
        have hδp := mul_le_mul_of_nonneg_left hp hδ.le
        rcases hr with rfl | rfl
        · linarith only [(abs_lt.mp hfu).1, hδp]
        · linarith only [(abs_lt.mp hfu).2, hδp]
      linarith only [mul_nonneg hh (ha u).le]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (ha t)]
  refine lt_of_le_of_lt ((div_le_iff₀ (ha t)).mpr ?_) (half_lt_self hε)
  change |b t| ≤ δ * a t
  exact abs_le.mpr ⟨by linarith only [both (-1) (Or.inr rfl)],
    by linarith only [both 1 (Or.inl rfl)]⟩

variable (x : Bianchi32.Data)

/-- The off-diagonal shear divided by the exceptional structure coefficient
decays along any interior orbit converging to the positive shear endpoint. -/
theorem sharp_ratio (h : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp)) :
    Tendsto (fun t => orbit x.val t 3 / orbit x.val t 5) atTop (𝓝 0) := by
  let c := fun t => 2 * radial (orbit x t) + 2 * orbit x t 0 + orbit x t 1
  let p := fun t => 2 * (1 + orbit x t 0)
  let f := fun t => -4 * orbit x t 4
  have hi := tendsto_pi_nhds.mp h
  have h0 : Tendsto (fun t => orbit x t 0) atTop (𝓝 0) := by
    simpa [Trap.sharp] using hi 0
  have h1 : Tendsto (fun t => orbit x t 1) atTop (𝓝 (Real.sqrt 3)) := by
    simpa [Trap.sharp] using hi 1
  refine tendsto_ratio_of_gap (a := fun t => orbit x t 5) (b := fun t => orbit x t 3)
    (c := c) (p := p) (f := f) (a_pos (orbit_path x) (orbit_pos x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [Trap.sharp] using hi 5
  · simpa [Trap.sharp] using hi 3
  · have hh (i : Fin 6) : Continuous (fun t => orbit x t i) :=
      (continuous_apply i).comp (orbit_path x).cont
    unfold c radial
    exact ((continuous_const.mul (((hh 4).pow 2).add ((hh 5).pow 2))).add
      (continuous_const.mul (hh 0))).add (hh 1)
  · have hs : (1 : ℝ) < Real.sqrt 3 := by
      nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    filter_upwards [h0.eventually_const_lt (show -1/4 < (0 : ℝ) by norm_num),
      h1.eventually_const_lt hs] with t ht ht'
    unfold c p radial
    constructor
    · linarith [sq_nonneg (orbit x t 4), sq_nonneg (orbit x t 5)]
    · linarith
  · simpa [Trap.sharp, f] using (hi 4).const_mul (-4)
  · intro t
    apply ((orbit_path x).at_i t 5).congr_deriv
    simp [field, c, p]
    left
    ring
  · intro t
    apply ((orbit_path x).at_i t 3).congr_deriv
    simp [field, c, f]
    ring

theorem sharp_height (h : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp)) :
    Tendsto (seedHeight x) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t => orbit x t 0) atTop (𝓝 0) := by
    simpa [Trap.sharp] using tendsto_pi_nhds.mp h 0
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (h0.eventually_const_lt (show -1/2 < (0 : ℝ) by norm_num))
  have hb : Tendsto (fun t => seedHeight x T * Real.exp T * Real.exp (-t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (seedHeight x T * Real.exp T)
  apply squeeze_zero_norm' _ hb
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (seedHeight_pos x t), Real.exp_neg,
    ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  apply neg_le_neg_iff.mp
  refine Growth.mono_of_rate (g := fun u => -(seedHeight x u * Real.exp u)) ht ?_
  intro u hu
  refine ⟨_, ((seedHeight_deriv x u).mul (Real.hasDerivAt_exp u)).neg, ?_⟩
  have hu0 : 0 ≤ 1 + 2 * orbit x u 0 := by linarith only [hT u hu.1]
  linarith only [mul_nonneg (mul_nonneg hu0 (seedHeight_pos x u).le) (Real.exp_pos u).le]

/-- At the sharp endpoint both seed potentials decay, without any divergence
hypothesis on the occupation clock. -/
theorem sharp_seed_limits (h : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp)) :
    Tendsto (seedTwist x) atTop (𝓝 0) ∧ Tendsto (seedHeight x) atTop (𝓝 0) := by
  have hh := sharp_height x h
  refine ⟨?_, hh⟩
  unfold seedTwist
  simpa only [← mul_div_assoc, mul_zero] using
    (hh.const_mul (-(Real.sqrt 3 / 2))).mul (sharp_ratio x h)

end Nonlinear
