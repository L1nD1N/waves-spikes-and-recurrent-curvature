module
public import Repeated.Main
public import Transition.Tilt

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

/-! # Growth in the constrained augmented variables

The fixed-level measurement is a projection of (f,b,p) plus a single
displacement proportional to p − 2b. Its coefficients remain bounded
on approach to a regular center, including when c tends to zero.
-/

private def displacement (a : Base ℂ) (w : ℂ) : Wave :=
  ![-a.B 0 / rate a, -a.B 3 / rate a, -a.M / rate a, -(w+a.lam) / rate a]

private theorem output_bound (a : Base ℂ) (w : ℂ) (m : Mode ℂ)
    (hb : a.b w m = a.read w (a.f w m)) :
    ‖outputs a w (a.f w m)‖ ≤ (1 + 3*‖displacement a w‖) * ‖a.augment w m‖ := by
  let A := a.augment w m
  let y : Wave := ![A.1 0, A.1 3, A.2.1, 0]
  have h₁ : ‖A.2.1‖ ≤ ‖A‖ := (norm_fst_le A.2).trans (norm_snd_le A)
  have h₂ : ‖A.2.2‖ ≤ ‖A‖ := (norm_snd_le A.2).trans (norm_snd_le A)
  have hy : ‖y‖ ≤ ‖A‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i => ?_
    fin_cases i
    · exact (norm_le_pi_norm A.1 0).trans (norm_fst_le A)
    · exact (norm_le_pi_norm A.1 3).trans (norm_fst_le A)
    · exact h₁
    · simp [y]
  have hs : ‖A.2.2 - 2*A.2.1‖ ≤ 3*‖A‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have he : outputs a w (a.f w m) = y + (A.2.2 - 2*A.2.1) • displacement a w := by
    funext i
    fin_cases i <;> simp [outputs, displacement, y, A, Base.augment, hb] <;> ring
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul]
  exact (add_le_add hy (mul_le_mul_of_nonneg_right hs (norm_nonneg _))).trans_eq (by
    change ‖A‖ + 3*‖A‖*‖displacement a w‖ = (1 + 3*‖displacement a w‖) * ‖A‖
    ring)

variable {x : Data} {T : ℕ → ℝ} {q : State} {k : ℝ}

private theorem displacement_continuous (w : ℂ)
    (h : q = visitCenter ∨ q = Bianchi51.flip visitCenter) :
    ContinuousAt (fun z => displacement (bg z) w) q := by
  obtain ⟨hd,hΔ,hg,_⟩ := regular_center h
  have ha : q 5 = 0 := by rcases h with rfl|rfl <;> norm_num [Bianchi51.flip,visitCenter]
  have htilt : 1 - (bg q).e^2 ≠ 0 := by
    simp [bg, Base.e, Base.toComplex, tilt, vi, ha]
  have hu (i : Fin 4) : ContinuousAt (fun y => (bg y).U i) q := by
    change ContinuousAt (fun y => ((2 * (vi y).num i / (vi y).delta : ℝ) : ℂ)) q
    apply Complex.continuous_ofReal.continuousAt.comp
    refine ContinuousAt.div ?_ ?_ ?_
    · fin_cases i <;> simp [VI.num, vi] <;> fun_prop
    · simp only [VI.delta, vi]
      fun_prop
    · exact hΔ
  have he : ContinuousAt (fun y => (bg y).e) q := by
    refine (continuousAt_const (y := ((1 : ℝ) : ℂ))).mul ?_
    apply Complex.continuous_ofReal.continuousAt.comp
    exact (continuous_apply 5).continuousAt.div
      (continuousAt_const.sub (continuous_apply 1).continuousAt) hd
  have hn : ContinuousAt (fun y => (bg y).N) q := by
    change ContinuousAt (fun y => ((12 * (vi y).r ^ 2 / (vi y).delta : ℝ) : ℂ)) q
    apply Complex.continuous_ofReal.continuousAt.comp
    refine ContinuousAt.div ?_ ?_ ?_
    · exact continuousAt_const.mul ((continuous_apply 2).continuousAt.pow 2)
    · simp only [vi, VI.delta]
      fun_prop
    · exact hΔ
  have hr := (regular_continuous hd hΔ).2
  have hb (i : Fin 4) : ContinuousAt (fun y => (bg y).B i) q := by
    fin_cases i <;> simp [Base.B, unmix, Transition.Tilt.mix, J, F] <;>
      fun_prop (disch := assumption)
  have hm : ContinuousAt (fun y => (bg y).M) q := by
    unfold Base.M dot
    fun_prop
  refine continuousAt_pi.mpr fun i => ?_
  fin_cases i
  · exact (hb 0).neg.div hr hg.1
  · exact (hb 3).neg.div hr hg.1
  · exact hm.neg.div hr hg.1
  · exact (continuousAt_const.add ((hn.div_const 2).sub continuousAt_const)).neg.div hr hg.1

private theorem grows_of_bound {y z : ℕ → ℝ} (h : Grows T y) (hy : ∀ j, 0 ≤ y j)
    {C : ℝ} (hc : 0 < C) (he : ∀ᶠ j in atTop, y j ≤ C * z j) : Grows T z := by
  obtain ⟨hl,c,hc',h⟩ := h
  constructor
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (C*b)),he] with j hj hj'
    exact le_of_mul_le_mul_left (hj.trans hj') hc
  · refine ⟨c/C^4, div_pos hc' (pow_pos hc _), fun p hp => ?_⟩
    filter_upwards [h p hp,he] with j hj hj'
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hc _)]
    refine hj.trans ?_
    calc
      _ ≤ (j:ℝ)^(4*p) * (C*z j)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hy j) hj' 4) (by positivity)
      _ = _ := by ring

/-- For almost every single input the same physical solution has both
intrinsic signals and growth in the augmented state of the one-pass problem. -/
theorem Returns.augmented (r : Returns x T q) (hk : k ≠ 0) (s : ℝ) :
    ∀ᵐ v : Wave ∂volume, ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧ Signals x k T m ∧
      Grows T (fun j => ‖(state x (T j)).augment (freq k) (m (T j))‖) := by
  let C := ‖displacement (bg q) (freq k)‖ + 1
  have hc : ‖displacement (bg q) (freq k)‖ < C := lt_add_one _
  have hb : ∀ᶠ j in atTop, ‖displacement (state x (T j)) (freq k)‖ < C :=
    ((displacement_continuous (freq k) r.center).tendsto.comp r.approach).norm.eventually_lt_const hc
  filter_upwards [r.signals hk s] with v hv
  obtain ⟨m,hm,hs⟩ := hv
  refine ⟨m,hm,hs,?_⟩
  have hC : 0 < 1+3*C := by unfold C; positivity
  apply grows_of_bound (hs.1 (fun _ => 0) (fun _ => 0)) (fun _ => norm_nonneg _) hC
  filter_upwards [r.regular,hb] with j hj hj'
  let a := tilt (vi (orbit x (T j)))
  have hi := interior r.positive (T j)
  have he : 1 - (state x (T j)).e^2 ≠ 0 := a.toComplex_tilt hi.e
  have hd : (state x (T j)).denom (freq k) ≠ 0 := a.denom_ne k hk
  have hD : (state x (T j)).coeff (freq k) ≠ 0 := a.coeff_ne k hk hi.c
  have hread := (state x (T j)).b_eq_read (freq k) he hi.constraint hd hD (hm.momentum (T j))
  have ho : decoded x k m (T j) 0 0 =
      outputs (state x (T j)) (freq k) ((state x (T j)).f (freq k) (m (T j))) := by
    rw [hm.decoded_eq r.positive hk hj.1.1, hm.projected, ← observation_apply, raw,
      Matrix.mulVec_smul, Repeated.measured, ← Matrix.mulVec_mulVec]
    rfl
  rw [ho]
  exact (output_bound _ _ _ hread).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hj']) (norm_nonneg _))

end Repeated
