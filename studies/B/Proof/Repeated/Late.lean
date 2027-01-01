module
public import Repeated.RegularTransfer
public import Repeated.Crossings

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

/-! # Exact crossings on one background -/

structure Returns (x : Data) (T : ℕ → ℝ) (q : State) : Prop where
  positive : x ∈ positiveData
  ordered : StrictMono T
  late : Tendsto T atTop atTop
  cut : ∀ j, orbit x (T j) 0 = -1
  transverse : ∀ j, 0 < field (orbit x (T j)) 0
  index : ∀ j : ℕ, (j:ℝ) ≤ Sclock x (T j)
  growth : ∃ c : ℝ, 0 < c ∧ ∀ j, c*T j ≤ Real.exp (Sclock x (T j))
  center : q = visitCenter ∨ q = Bianchi51.flip visitCenter
  approach : Tendsto (fun j => orbit x (T j)) atTop (𝓝 q)

theorem returns : ∀ᵐ x ∂volume, x ∈ luData → ∃ T q, Returns x T q := by
  filter_upwards [crossings_quantitative] with x h hx
  obtain ⟨hp,T,ho,hl,hc,ht,hi,_,hg,q,hq,ha⟩ := h hx
  exact ⟨T,q,hp,ho,hl,hc,ht,hi,hg,hq,ha⟩

theorem regular_center {q : State} (h : q = visitCenter ∨ q = Bianchi51.flip visitCenter) :
    (vi q).d ≠ 0 ∧ (vi q).delta ≠ 0 ∧ Good q ∧ (bg q).U 3 ≠ 0 := by
  have hh : q 5 = 0 ∧ q 2 = 0 ∧ q 4 ≠ 0 ∧ q 0 = -1 ∧ 0 < 2 - q 1 := by
    rcases h with rfl|rfl <;> norm_num [Bianchi51.flip,visitCenter]
  obtain ⟨ha,hr,hn,hx,hd⟩ := hh
  have hδ : (vi q).delta ≠ 0 := by
    simpa [vi, VI.delta, ha] using pow_ne_zero 2 hd.ne'
  have hw : (tilt (vi q)).U 3 ≠ 0 := by
    change 2 * (vi q).num 3 / (vi q).delta ≠ 0
    apply div_ne_zero _ hδ
    simp [vi, VI.num, ha, VI.rho, hd.ne', hn]
  have hW : (bg q).U 3 ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have he : (bg q).e = 0 := by simp [bg, Base.e, Base.toComplex, tilt, vi, ha]
  refine ⟨hd.ne', hδ, ⟨?_, by simpa [pivot, he] using hW⟩, hW⟩
  have hX : (tilt (vi q)).U 0 = 0 := by simp [tilt, vi, VI.U, VI.num, hx, ha]
  have hN : (tilt (vi q)).N = 0 := by simp [tilt, vi, VI.N, hr]
  have hr' : 0 < 4 + (tilt (vi q)).U 0 - 2*(tilt (vi q)).M := by
    let u := (tilt (vi q)).U
    rw [Base.M, hN, hX]
    change 0 < 4+(0:ℝ)-2*(1-dot u u/4+0/4)
    unfold dot
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  rw [rate, bg, M_cast]
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using! Complex.ofReal_ne_zero.mpr hr'.ne'

variable {x : Data} {T : ℕ → ℝ} {q : State} {k : ℝ}

theorem boundary_late (hd : (vi q).d ≠ 0) (hΔ : (vi q).delta ≠ 0) (h : Good q) :
    ContinuousAt boundary q ∧ boundary q ≠ 0 := by
  obtain ⟨hp,hr⟩ := regular_continuous hd hΔ
  have hden := mul_ne_zero h.1 (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hΔ))
  have hd' : ContinuousAt (fun y => (vi y).d) q :=
    continuousAt_const.sub (continuous_apply 1).continuousAt
  have hδ : ContinuousAt (fun y => (vi y).delta) q :=
    (hd'.pow 2).sub ((continuous_apply 5).continuousAt.pow 2)
  exact ⟨(hp.mul ((Complex.continuous_ofReal.continuousAt.comp hd').pow 2)).div
    (hr.mul ((Complex.continuous_ofReal.continuousAt.comp hδ).pow 2)) hden,
    div_ne_zero (mul_ne_zero h.2 (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hd))) hden⟩

theorem Returns.regular (h : Returns x T q) :
    ∀ᶠ j in atTop, Good (orbit x (T j)) ∧ (bg (orbit x (T j))).U 3 ≠ 0 := by
  obtain ⟨hd,hΔ,hg,hw⟩ := regular_center h.center
  obtain ⟨hp,hr⟩ := regular_continuous hd hΔ
  have hu := (relBoundary_late hd hΔ hw).2.2
  exact h.approach.eventually (((hr.eventually_ne hg.1).and
    (hp.eventually_ne hg.2)).and (hu.eventually_ne hw))

/-- A fixed continuous nonzero endpoint factor produces the cumulative gain. -/
def Expands (x : Data) (T : ℕ → ℝ) (P : ℕ → Mat) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * Real.exp (2*Sclock x (T j)) ≤ ‖(P j).det‖

theorem Returns.expand {P : ℕ → Mat} (h : Returns x T q) {B : State → ℂ}
    (hc : ContinuousAt B q) (hb : B q ≠ 0) {D : ℂ} (hd : D ≠ 0)
    (formula : ∀ᶠ j in atTop, (P j).det =
      (Real.exp (2*Sclock x (T j)) : ℂ) * (B (orbit x (T j)) / D)) :
    Expands x T P := by
  have ht := ((hc.tendsto.comp h.approach).div_const D).norm
  have hp := norm_pos_iff.mpr (div_ne_zero hb hd)
  refine ⟨_,half_pos hp,?_⟩
  filter_upwards [formula, ht.eventually_const_lt (half_lt_self hp)] with j hj hj'
  rw [hj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm]
  exact mul_le_mul_of_nonneg_left hj'.le (Real.exp_pos _).le

theorem Returns.measured (h : Returns x T q) (hk : k ≠ 0) (s : ℝ) :
    Expands x T (fun j => Repeated.measured x k s (T j)) := by
  obtain ⟨hd,hΔ,hg,_⟩ := regular_center h.center
  obtain ⟨hc,hb⟩ := boundary_late hd hΔ hg
  refine h.expand hc hb (mul_ne_zero (mul_ne_zero two_ne_zero (freq_ne hk))
    (weight_ne h.positive hk s)) ?_
  filter_upwards [h.regular] with j hj
  exact measured_volume h.positive hk hj.1.1 s

theorem Returns.relational (h : Returns x T q) (hk : k ≠ 0) (s : ℝ) :
    Expands x T (fun j => relMeasured x k s (T j)) := by
  obtain ⟨hd,hΔ,_,hw⟩ := regular_center h.center
  obtain ⟨hc,hb,_⟩ := relBoundary_late hd hΔ hw
  have hn : freq k + 3 ≠ 0 := by
    intro he
    exact hk (by simpa [freq] using congrArg Complex.im he)
  refine h.expand hc hb (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (freq_ne hk))
    hn) (weight_ne h.positive hk s)) ?_
  filter_upwards [h.regular] with j hj
  exact relMeasured_volume h.positive hk hj.2 s

end Repeated
