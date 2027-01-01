module
public import Nonlinear.TrapRates

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

variable {d : Data} {s t δ : ℝ}

theorem continuous_h2 (d : Data) :
    Continuous (fun t => hh (orbit d.val t) ^ 2) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((Growth.derivH (orbit_path _) (Free.sector d t).2.1).pow 2).continuousAt

theorem estimate_E (hs : δ ≤ 1 / 5) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, Band δ (orbit d.val s)) :
    ee (orbit d.val 0) ≤ ee (orbit d.val t) := by
  have hh2 : hh (orbit d.val t) ^ 2 ≤ hh (orbit d.val 0) ^ 2 * Real.exp (0*t) := by
    refine compare ht (continuous_h2 d) ?_
    intro s hst
    have hq := Free.sector d s
    have hi := h s hst
    have hp : pitch (orbit d.val s) ≤ 0 := by
      unfold pitch
      linarith [(rate_bounds hs hq hi).2, Growth.e_nonneg hq.2.1]
    exact ⟨_, deriv_square hi.1.1, mul_le_mul_of_nonneg_right hp (sq_nonneg _)⟩
  simp only [zero_mul,Real.exp_zero,mul_one] at hh2
  linarith [hsq (Free.sector d 0).2.1, hsq (Free.sector d t).2.1]

theorem estimate_H (hs : δ ≤ 1 / 5) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, Band δ (orbit d.val s)) :
    hh (orbit d.val t) ^ 2 ≤ hh (orbit d.val 0) ^ 2 *
      Real.exp ((-2 * ee (orbit d.val 0))*t) := by
  refine compare ht (continuous_h2 d) ?_
  intro s hst
  have hi := h s hst
  have he := estimate_E hs hst.1.le fun z hz => h z ⟨hz.1, hz.2.trans hst.2⟩
  have hp : pitch (orbit d.val s) ≤ -2 * ee (orbit d.val 0) := by
    unfold pitch
    linarith [(rate_bounds hs (Free.sector d s) hi).2]
  exact ⟨_, deriv_square hi.1.1, mul_le_mul_of_nonneg_right hp (sq_nonneg _)⟩

theorem estimate_B (hs : δ ≤ 1 / 5) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, Band δ (orbit d.val s)) :
    Bsq (orbit d.val t) ≤ Bsq (orbit d.val 0) * Real.exp ((-1/3)*t) := by
  have hc : Continuous (fun s => Bsq (orbit d.val s)) :=
    continuous_iff_continuousAt.mpr fun s =>
    (derivBsq (orbit_path _) (Free.sector d s).2.1).continuousAt
  refine compare ht hc ?_
  intro s hst
  have hq := Free.sector d s
  refine ⟨_, derivBsq (orbit_path _) hq.2.1,
    mul_le_mul_of_nonneg_right ?_ (Bsq_pos hq.2.1).le⟩
  linarith [du_bound hs hq (h s hst)]

theorem estimate_r (hs : δ ≤ 1 / 5) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, Band δ (orbit d.val s)) :
    orbit d.val t 2 ^ 2 ≤ orbit d.val 0 2 ^ 2 * Real.exp ((-2)*t) := by
  have hc : Continuous (fun s => orbit d.val s 2 ^ 2) :=
    continuous_iff_continuousAt.mpr fun s => (deriv_r2 d s).continuousAt
  refine compare ht hc ?_
  intro s hst
  refine ⟨_, deriv_r2 d s, mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
  linarith [dm_bound hs (Free.sector d s) (h s hst)]

theorem preserve (hd : 0 < δ) (hs : δ ≤ 1 / 5)
    (h0 : Ready δ (orbit d.val 0)) (ht : 0 ≤ t)
    (h : ∀ s ∈ Ioo 0 t, Band δ (orbit d.val s)) :
    Ready δ (orbit d.val t) := by
  have hn : -(hh (orbit d.val t) ^ 2) ≤ -(hh (orbit d.val 0) ^ 2) *
      Real.exp ((-5)*t) := by
    refine compare ht (continuous_h2 d).neg ?_
    intro s hst
    have hi := h s hst
    have hp : -5 ≤ pitch (orbit d.val s) := (rate_bounds hs (Free.sector d s) hi).1
    refine ⟨_, (deriv_square hi.1.1).neg, ?_⟩
    simp only [Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (hh (orbit d.val s)))]
  have he := estimate_E hs ht h
  have hb : Bsq (orbit d.val t) ≤ Bsq (orbit d.val 0) := by
    refine (estimate_B hs ht h).trans (mul_le_of_le_one_right
      (Bsq_pos (Free.sector d 0).2.1).le (Real.exp_le_one_iff.mpr ?_))
    linarith
  have hr : orbit d.val t 2 ^ 2 ≤ orbit d.val 0 2 ^ 2 := by
    refine (estimate_r hs ht h).trans
      (mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr ?_))
    linarith
  have hz : -(zz (orbit d.val t) - 10 * Bsq (orbit d.val t)) ≤
      -(zz (orbit d.val 0) - 10 * Bsq (orbit d.val 0)) * Real.exp (0*t) := by
    have hc : Continuous (fun s => zz (orbit d.val s) - 10 * Bsq (orbit d.val s)) :=
      continuous_iff_continuousAt.mpr fun s => (deriv_margin d s).continuousAt
    refine compare ht hc.neg ?_
    intro s hst
    have hq := Free.sector d s
    have hi := h s hst
    have ha := Bsq_pos hq.2.1
    have hz : 0 ≤ zz (orbit d.val s) := by linarith [hi.1.2.2.1]
    have hρ : 0 ≤ radial (orbit d.val s) := by unfold radial; positivity
    refine ⟨_, (deriv_margin d s).neg, ?_⟩
    linarith only [mul_nonneg hρ hz, ha, sq_nonneg (orbit d.val s 2),
      mul_le_mul_of_nonneg_right (du_bound hs hq hi) ha.le]
  simp only [zero_mul,Real.exp_zero,mul_one] at hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hn'
    have hpos := mul_pos (sq_pos_of_ne_zero h0.1) (Real.exp_pos ((-5)*t))
    rw [hn'] at hn
    linarith
  · linarith [h0.2.1]
  · linarith [h0.2.2.1]
  · linarith [h0.2.2.2, mul_le_mul_of_nonneg_left he hd.le]

end Nonlinear.Trap
