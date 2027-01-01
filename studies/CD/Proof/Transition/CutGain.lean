module
public import Transition.CutGainError
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.PhysicalGain
open Set Filter Tilt Gain
open scoped Topology Real

/-! ## Gain with identical cut coordinates on the two backgrounds

The small pivot costs exp(3L/2) at entry. The actual four-component
generator has an eventual energy bound of 9/2, retaining the original
error budget with exponent 6 even before rescaling the output.
-/

theorem Center.close {L ε : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ}
    (h : Center L ε a R) (hL : 0 ≤ L) (hs : centerLoss L ε ≤ 1/2) :
    Clock.Close (3/2) (3/2) L (ε * Real.exp (Background.K (3/2) * (L+2))) a R := by
  have hn : 8 + 4*(3/2 : ℝ)^2 = 17 := by norm_num
  exact (Clock.of_center_sharp (M := 3/2) (m := 3/2) (A := a) (R := R)
    (by norm_num) hL h.equations h.radius h.anchor h.dradius h.shear h.tilt h.twist h.speed
    (by rw [hn]; exact hs)).1

theorem Center.near {L ε : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ}
    (h : Center L ε a R) (hL : 0 ≤ L) (hs : centerLoss L ε ≤ 1/2)
    (t : ℝ) (ht : t ∈ Icc (-L) 0) :
    Near (Clock.matched L a R t) t (centerLoss L ε) := by
  rw [← center_error]
  exact (h.close hL hs).near (Icc_subset_Icc_right hL ht)

theorem Center.speed_entry {L ε : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ}
    (h : Center L ε a R) (hL : 0 ≤ L) (hs : centerLoss L ε ≤ 1/2) :
    |(Clock.matched L a R (-L)).c / Real.exp (- -L) - 1| ≤ centerLoss L ε := by
  rw [← center_error]
  exact (h.close hL hs).speed_bound_matched (left_mem_Icc.mpr (neg_le_self hL))

variable {L ε : ℕ → ℝ} {A : ℕ → ℝ → Base ℝ} {R : ℕ → ℝ → ℝ}

private theorem lower_rate {D : ℕ → ℝ} {r : ℝ} (hr : r ≤ 6) (hL : ∀ n, 0 ≤ L n)
    (hp : ∀ n, 0 ≤ D n)
    (hd : Tendsto (fun n => D n * Real.exp (6 * L n)) atTop (𝓝 0)) :
    Tendsto (fun n => D n * Real.exp (r * L n)) atTop (𝓝 0) :=
  squeeze_zero (fun n => mul_nonneg (hp n) (Real.exp_pos _).le)
    (fun n => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (hL n))) (hp n)) hd

/-- Both pivots are eventually nonzero. The actual four-component
input lifts to an admissible jet with exactly the reference cut. -/
theorem cut_valid_center
    (hL : ∀ n, 0 ≤ L n) (h : ∀ n, Center (L n) (ε n) (A n) (R n))
    (hs : ∀ n, centerLoss (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => centerLoss (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop,
      let a := Clock.matched (L n) (A n) (R n) (-L n)
      let b := a.toComplex
      let ω := freq (kappa (L n))
      let m := b.lift ω (CutGain.input a (L n)).ofLp
      let y := b.augment ω m
      b.U 3 ≠ 0 ∧ b.pivot ≠ 0 ∧ b.lin ω m = 0 ∧ b.Admissible ω y ∧
        y = b.fromCoords ω (CutGain.cut (L n)) ∧ b.coords y = CutGain.cut (L n) := by
  have ha (n) := (h n).near (hL n) (hs n) _ (left_mem_Icc.mpr (neg_nonpos.mpr (hL n)))
  have ht := lower_rate (r := 3/2) (by norm_num) hL (fun n => (ha n).nonneg) hd
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/4))] with n hn
  obtain ⟨hw,hv⟩ := CutGain.pivots (hL n) (ha n) hn.le
  have hw' := norm_pos_iff.mp ((Real.exp_pos _).trans_le hw)
  have hv' := norm_pos_iff.mp ((Real.exp_pos _).trans_le hv)
  have hc := speed_bound (ha n) (hs n) (neg_nonpos.mpr (hL n))
  exact ⟨hw',hv',CutGain.recover _ _ (by linarith only [hc]) hw' hv'⟩

theorem cut_readout_error {U : ℕ → ℝ → Op}
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (h : ∀ n, Center (L n) (ε n) (A n) (R n))
    (hs : ∀ n, centerLoss (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => centerLoss (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0))
    (hU : ∀ n, IsTransfer (generator (Clock.matched (L n) (A n) (R n)) (L n)) (U n) (-L n) 0) :
    Tendsto (fun n =>
      crest (A n) (L n) (U n 0 (CutGain.input (Clock.matched (L n) (A n) (R n) (-L n)) (L n))) -
      crest (A n) (L n) (U n 0 (incoming (L n)))) atTop (𝓝 0) := by
  let B n := Clock.matched (L n) (A n) (R n)
  let D n := centerLoss (L n) (ε n)
  have ha (n) (t) (ht : t ∈ Icc (-L n) 0) : Near (B n t) t (D n) :=
    (h n).near (hL n) (hs n) t ht
  have hi (n) := ha n _ (left_mem_Icc.mpr (neg_nonpos.mpr (hL n)))
  have ho (n) : Near (A n 0) 0 (D n) := by
    have H := ha n _ (right_mem_Icc.mpr (neg_nonpos.mpr (hL n)))
    unfold B at H
    rw [matched_zero ((h n).close (hL n) (hs n)).toData] at H
    exact H
  have hp (n) := (hi n).nonneg
  have hk (n) : 0 < kappa (L n) := Real.exp_pos _
  have hk1 (n) : kappa (L n) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL n))
  have hk0 : Tendsto (fun n => kappa (L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hl
  have hm : Tendsto (fun n => D n / kappa (L n)) atTop (𝓝 0) := by
    simpa only [kappa, Real.exp_neg, div_inv_eq_mul, one_mul] using
      lower_rate (r := 1) (by norm_num) hL hp hd
  have ht := lower_rate (r := 3/2) (by norm_num) hL hp hd
  obtain ⟨C,hC,hcut⟩ := CutGain.input_bound
  obtain ⟨K,hK,hblock⟩ := block_bound
  obtain ⟨M,r,hM,hr,hsample⟩ := sample_bound
  have hkS : ∀ᶠ n in atTop, K * (D n / kappa (L n)) < 1/2 :=
    (hm.const_mul K).eventually (gt_mem_nhds (by norm_num))
  have hmS : ∀ᶠ n in atTop, M * (D n / kappa (L n)) < 1 :=
    (hm.const_mul M).eventually (gt_mem_nhds (by norm_num))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hh := hd.const_mul (6*C)
  rw [mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    hkS, hmS, hk0.eventually (gt_mem_nhds hr), hm.eventually (gt_mem_nhds hr)]
    with n hn hK' hM' hk' hm'
  have hu : ‖U n 0‖ ≤ Real.exp (9/2 * L n) := by
    have hB : EnergyBound (generator (B n) (L n)) (9/2) (-L n) 0 := by
      apply energyBound_fourier (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp selfAdjoint)
      apply energyBound_of_norm_le
      intro t ht
      have H := ha n t (Ico_subset_Icc_self ht)
      have hd' := hblock H (hs n) (speed_bound H (hs n) ht.2.le) (hk n) (hk1 n)
      refine (norm_le_norm_sub_add _ (lower t)).trans ?_
      linarith only [hd',hK',lower_bound t]
    simpa only [zero_sub, neg_neg] using
      (hU n).norm_le hB (right_mem_Icc.mpr (neg_nonpos.mpr (hL n)))
  have hp' : ‖sample (A n 0) (kappa (L n))‖ ≤ 6 := by
    have hb := hsample (ho n) (hs n) (hk n) (hk1 n) hk' hm'
    refine (norm_le_norm_sub_add _ (probe (kappa (L n)))).trans ?_
    linarith only [hb,hM',probe_bound (hk n).le (hk1 n)]
  have he : crest (A n) (L n) = sample (A n 0) (kappa (L n)) := funext fun x =>
    (sample_eq _ (hk n).ne' (by linarith only [speed_bound (ho n) (hs n) le_rfl]) x).symm
  have hi' := hcut (hL n) (hi n) ((h n).speed_entry (hL n) (hs n)) hn.le
  rw [he, ← map_sub, ← map_sub]
  refine ((sample (A n 0) _).le_of_opNorm_le hp' _).trans ?_
  refine (mul_le_mul_of_nonneg_left (((U n 0).le_of_opNorm_le hu _).trans
    (mul_le_mul_of_nonneg_left hi' (Real.exp_pos _).le)) (by norm_num : (0:ℝ) ≤ 6)).trans_eq ?_
  rw [show (6:ℝ)*L n = 9/2*L n + 3/2*L n by ring, Real.exp_add]
  unfold D
  ring

/-- The order three-halves gain under the same four cut coordinates
as the Taub wave, imposed using the actual inverse chart. -/
theorem exists_cut_gain_center
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (h : ∀ n, Center (L n) (ε n) (A n) (R n))
    (hs : ∀ n, centerLoss (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => centerLoss (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ → Op,
      (∀ n, IsTransfer (generator (Clock.matched (L n) (A n) (R n)) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n)
        (U n 0 (CutGain.input (Clock.matched (L n) (A n) (R n) (-L n)) (L n))))
        atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n)
        (U n 0 (CutGain.input (Clock.matched (L n) (A n) (R n) (-L n)) (L n)))) atTop atTop := by
  obtain ⟨U,hU,hg,_⟩ := exists_gain_center hl hL h hs hd
  have he := cut_readout_error hl hL h hs hd hU
  have hk : Tendsto (fun n => kappa (L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hl
  have hz : Tendsto (fun n => √(kappa (L n))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun _ =>
      Real.sqrt_pos.mpr (Real.exp_pos _)⟩
    simpa using hk.sqrt
  let out n := crest (A n) (L n)
    (U n 0 (CutGain.input (Clock.matched (L n) (A n) (R n) (-L n)) (L n)))
  have hf : Tendsto (fun n => √(kappa (L n)) * out n) atTop (𝓝 (111/50)) := by
    have hh := (hk.sqrt.mul he).add hg
    simpa only [mul_zero, zero_add, mul_sub, sub_add_cancel] using hh
  refine ⟨U,hU,hf,?_⟩
  apply ((tendsto_inv_nhdsGT_zero.comp hz).atTop_mul_pos (by norm_num) hf).congr
  intro n
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (Real.exp_pos _)).ne' _

end Transition.PhysicalGain
