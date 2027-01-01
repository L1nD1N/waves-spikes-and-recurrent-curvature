module
public import Transition.InstanceBase
public import Transition.OnShell
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Interior
open Filter Set Tilt Gain PhysicalGain Counterfactual
open scoped Topology Real

/-- Conditions along the interval, including the spatial constraint,
the exceptional relation and the nonvanishing twist. -/
def RegularWindow (L : ℝ) (a : ℝ → Base ℝ) : Prop :=
  ∀ s ∈ Clock.window L, |(a s).e| < 1 ∧ 0 < (a s).N ∧ 0 < (a s).c ∧
    (a s).constraint = 0 ∧ (a s).U 2 + (a s).e*((a s).U 0 + 4) = 0

theorem Window.regular {L : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ} {q : VI}
    (h : Window L q a R) : RegularWindow L a := by
  have hc := (h.data.close h.length (small_loss h.length)).toData
  have he (u) (hu : u ∈ Clock.window L) : |(a u).e| < 1 :=
    (hc.tilt u hu).trans_lt (by linarith only [hc.small_error])
  obtain ⟨hC,_,_,_,_,hZ⟩ :=
    q.on_shell (c := 1) one_ne_zero h.seed.gauss h.seed.momentum h.seed.rpos.ne'
  have H := h.data.equations.onShell h.length he (by rw [h.center]; exact h.seed.strength_pos)
    (by rw [h.center]; exact one_pos) (by rw [h.center]; exact hC) (by rw [h.center]; exact hZ)
  exact fun s hs => ⟨he s hs, H s hs⟩

/-- All four incoming entries agree, after using the cut identification,
with the initial data for the comparison solution. -/
theorem free_cut {L : ℝ} {y : ℝ → Wall.Quad} (hy : Matched (kappa L) y) :
    (fun i => (y (-L) i : ℂ)) = CutGain.cut L := by
  have hh := hy.1
  rw [show Real.log (kappa L) = -L from Real.log_exp _] at hh
  rw [hh]
  rfl

def Result (L : ℕ → ℝ) (a : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ)
    (U : ℕ → ℝ → Op) : Prop :=
  (∀ n, IsTransfer (generator (Clock.matched (L n) (a n) (R n)) (L n))
    (U n) (-L n) 0) ∧
  (∀ n, (1/2 ≤ ‖CutGain.cut (L n)‖ ∧ ‖CutGain.cut (L n)‖ ≤ 7) ∧
    (∃ y, Matched (kappa (L n)) y) ∧
    ∀ y, Matched (kappa (L n)) y →
      (fun i => (y (-L n) i : ℂ)) = CutGain.cut (L n) ∧
      |freeSignal (kappa (L n)) y| ≤ 5 * √53 * kappa (L n)^2 * √(kappa (L n))) ∧
  (∀ᶠ n in atTop, Entry (L n) (a n) (R n)) ∧
  (Tendsto (fun n => √(kappa (L n)) * output (L n) (a n) (R n) (U n))
      atTop (𝓝 (111/50))) ∧
  (Tendsto (fun n => output (L n) (a n) (R n) (U n)) atTop atTop) ∧
  ∀ M : ℝ, ∀ᶠ n in atTop, ∀ y, Matched (kappa (L n)) y →
    M + |freeSignal (kappa (L n)) y| < output (L n) (a n) (R n) (U n)

/-- No recurrence assumption is needed once the initial errors meet the budget. -/
theorem gain_of_centers {L : ℕ → ℝ} {a : ℕ → ℝ → Base ℝ} {R : ℕ → ℝ → ℝ}
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hc : ∀ n, Center (L n) (tolerance (L n)) (a n) (R n)) :
    ∃ U : ℕ → ℝ → Op, Result L a R U := by
  have hs (n) := small_loss (hL n)
  have he := cut_valid_center hL hc hs (loss_tends hl)
  obtain ⟨U,hU,hg,hd⟩ := exists_cut_gain_center hl hL hc hs (loss_tends hl)
  have hk (n) : 0 < kappa (L n) := Real.exp_pos _
  have hk1 (n) : kappa (L n) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL n))
  refine ⟨U,hU,?_,he,hg,hd,?_⟩
  · intro n
    exact ⟨CutGain.cut_bounds _,exists_matched (hk n), fun _ hy =>
      ⟨free_cut hy, free_bound (hk n) (hk1 n) hy⟩⟩
  · intro M
    have ht : Tendsto (fun n => kappa (L n)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp hl,
        Eventually.of_forall hk⟩
    filter_upwards [(envelope_limit.comp ht).eventually_lt_const zero_lt_one,
      hd.eventually (eventually_gt_atTop (M+1))] with n hn ho
    intro y hy
    exact (add_lt_add_right ((free_bound (hk n) (hk1 n) hy).trans_lt hn) M).trans ho

theorem gain_of_windows {L : ℕ → ℝ} {a : ℕ → ℝ → Base ℝ} {q : ℕ → VI} {R : ℕ → ℝ → ℝ}
    (hl : Tendsto L atTop atTop) (hw : ∀ n, Window (L n) (q n) (a n) (R n)) :
    ∃ U : ℕ → ℝ → Op, Result L a R U :=
  gain_of_centers hl (fun n => (hw n).length) (fun n => (hw n).data)

/-- Existence from scratch in the normalized equations. The positive
twist data may vary with the window. No recurrence is assumed. -/
theorem one_transition (L : ℕ → ℝ) (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n) :
    ∃ (q : ℕ → VI) (a : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ) (U : ℕ → ℝ → Op),
      (∀ n, Window (L n) (q n) (a n) (R n) ∧ (q n).twist 1 1 1 ≠ 0 ∧
        RegularWindow (L n) (a n)) ∧ Result L a R U := by
  choose q a R hw using fun n => exists_window (hL n)
  obtain ⟨U,hU⟩ := gain_of_windows hl hw
  exact ⟨q,a,R,U,fun n => ⟨hw n,(hw n).seed.nonzero_twist,(hw n).regular⟩,hU⟩

end Transition.Interior
