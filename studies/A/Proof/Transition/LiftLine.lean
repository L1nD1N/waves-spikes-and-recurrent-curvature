module
public import Transition.CurvedMotion
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set

/-! The spatial relabeling line is differentiated before changing clocks.
The background equations keep h = e/c constant to first order. -/

private theorem line_B (a : Base ℝ) (i : Fin 4) :
    (a.B i : ℂ) = a.toComplex.B i := by
  fin_cases i <;> simp [Base.toComplex, Base.B, unmix, mix, J, F, Base.e]

private theorem line_Bdot (a : Base ℝ) (i : Fin 4) :
    (a.Bdot i : ℂ) = a.toComplex.Bdot i := by
  fin_cases i <;> simp [Base.Bdot, unmix, mix, J, Fu, Base.e, Base.lam,
    Base.M, dot, line_B, Base.toComplex, Matrix.vecHead, Matrix.vecTail]

private theorem line_Mdot (a : Base ℝ) :
    (a.Mdot : ℂ) = a.toComplex.Mdot := by
  simp [Base.Mdot, dot, line_B, Base.M, Base.toComplex]

private theorem line_h_deriv {L u : ℝ} {A : ℝ → Base ℝ}
    (hs : Clock.Evolution L A) (hu : u ∈ Clock.source L)
    (he : |(A u).e| < 1) (hc : (A u).c ≠ 0) :
    HasDerivAt (fun s => (A s).h) 0 u := by
  have dc := hs.dc u hu he
  have hd : HasDerivAt (fun s => (A s).e / (A s).c) 0 u := by
    apply ((hs.de u hu he).fun_div dc hc).congr_deriv
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [dc.continuousAt.eventually_ne hc] with s h
  exact (mul_div_cancel_right₀ (A s).h h).symm

private theorem line_deriv {L u : ℝ} {A : ℝ → Base ℝ}
    (hs : Clock.Evolution L A) (hu : u ∈ Clock.source L)
    (he : |(A u).e| < 1) (hc : (A u).c ≠ 0) (ω : ℂ) :
    HasDerivAt (fun s => (A s).toComplex.line ω) (A u).toComplex.lineDot u := by
  have dh := line_h_deriv hs hu he hc
  have dB := Curved.accel_deriv hs hu he
  rw [Curved.accel_eq_Bdot] at dB
  have dM := hs.dM hu he
  have dl : HasDerivAt (fun s => (A s).lam) ((A u).N * (A u).M) u := by
    apply (((hs.dN u hu he).div_const 2).sub_const 1).congr_deriv
    ring
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · apply hasDerivAt_pi.mpr
    intro i
    simpa [Base.line, Base.lineDot, line_B, line_Bdot, Base.toComplex] using
      (dh.fun_mul (hasDerivAt_pi.mp dB i)).ofReal_comp
  · simpa [Base.line, Base.lineDot, line_Mdot, Base.M, dot, Base.toComplex] using
      (dh.fun_mul dM).ofReal_comp
  · simpa [Base.line, Base.lineDot, Base.denom, Base.lam, Base.M, dot, Base.toComplex,
      mul_assoc] using (dh.fun_mul dl).ofReal_comp.const_add ω

/-- Two-sided derivative of the gauge line in matched time, including
the two endpoints of the observation interval. -/
theorem matched_line {L ε t : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}
    (hs : Clock.Evolution L A) (h : Clock.Data L ε A R) (ht : t ∈ Icc (-L) L) (ω : ℂ) :
    let B := fun s => (Clock.matched L A R s).toComplex
    HasDerivAt (fun s => (B s).line ω) (scale B t • (B t).lineDot) t := by
  intro B
  let u := Clock.inverse L R t
  have hu : u ∈ Clock.source L := h.inverse_mem ht
  have hw : u ∈ Clock.window L := Ioo_subset_Icc_self hu
  have he : |(A u).e| < 1 := (h.tilt u hw).trans_lt (by linarith [h.small_error])
  have hd := line_deriv hs hu he (h.c_pos hw).ne' ω
  have hscale : ((Uniform.clock (A u) (Real.exp (-t)) : ℝ) : ℂ) = scale B t := by
    simp [scale, B, Clock.matched, u, Uniform.clock, Base.toComplex, Base.logRate, Base.e]
  apply (hd.scomp t (h.inverse_deriv ht)).congr_deriv
  rw [← hscale, Complex.coe_smul]
  rfl

end Transition.Passage
