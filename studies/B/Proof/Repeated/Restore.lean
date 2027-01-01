module

public import Repeated.Line
public import Repeated.Lapse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Reconstruction of the full constrained mode along a single orbit. -/

@[expose] public section

noncomputable section

namespace Repeated

open Transition.Tilt BianchiZero BianchiPast BianchiAttractor

private def gaugeRate (a : Base ℂ) (w c : ℂ) (z : Wave) : ℂ :=
  c * (a.N * a.read w z / a.denom w)

private theorem lift_rate (a : Base ℂ) (w c : ℂ) (z : Wave) (hd : a.denom w ≠ 0) :
    (c • a.reduced w z,
      c * (a.rhs w (a.lift w z)).2.1 - gaugeRate a w c z * (a.line w).2.1, (0 : ℂ)) =
    c • a.rhs w (a.lift w z) - gaugeRate a w c z • a.line w := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · simp only [Prod.fst_sub, Prod.smul_fst, ← a.reduced_eq w z, smul_sub, smul_smul,
      gaugeRate, Base.line, mul_assoc]
    rfl
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul, Base.rhs, Base.lift,
      Base.line, gaugeRate, mul_assoc, div_mul_cancel₀ _ hd, sub_self]

private theorem rhs_add_line (a : Base ℂ) (w r : ℂ) (m : Mode ℂ) :
    a.rhs w (m + r • a.line w) = a.rhs w m + r • a.lineDot := by
  rw [← sub_neg_eq_add, ← neg_smul, a.rhs_sub, a.rhs_smul, a.rhs_line, neg_smul,
    sub_neg_eq_add]

private theorem restored_constraints {x : Data} (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    (t : ℝ) (r : ℂ) (z : Wave) :
    let a := state x t
    let m := a.lift (freq k) z + r • a.line (freq k)
    a.lin (freq k) m = 0 ∧ a.f (freq k) m = z := by
  let a := state x t
  have h := interior hx t
  have he : 1 - a.e ^ 2 ≠ 0 := (tilt (vi (orbit x t))).toComplex_tilt h.e
  have hc : a.constraint = 0 := h.constraint
  have hd : a.denom (freq k) ≠ 0 := (tilt (vi (orbit x t))).denom_ne k hk
  have hD : a.coeff (freq k) ≠ 0 := (tilt (vi (orbit x t))).coeff_ne k hk h.c
  dsimp only
  constructor
  · rw [← sub_neg_eq_add, ← neg_smul, a.lin_sub, a.lin_smul, a.lin_lift _ hD,
      a.lin_line _ he, hc, mul_zero, mul_zero, sub_zero]
  · rw [← sub_neg_eq_add, ← neg_smul, a.f_remove _ hd, a.f_lift]

private theorem speed_cont {x : Data} (hx : x ∈ positiveData) (t : ℝ) :
    ContinuousAt (speed x) t := by
  apply Complex.continuous_ofReal.continuousAt.comp
  exact (delta_deriv t).continuousAt.div (d_deriv t).continuousAt (interior hx t).d.ne'

/-- Integrating one scalar gauge rate restores the full solution. The gauge coefficient
vanishes on the prescribed initial slice and the reduced wave is unchanged at every time. -/
theorem restored {x : Data} (hx : x ∈ positiveData) {k : ℝ} (hk : k ≠ 0)
    (s : ℝ) (f : ℝ → Wave)
    (df : ∀ t, HasDerivAt f (speed x t • ((state x t).reduced (freq k) (f t))) t) :
    ∃ m : ℝ → Mode ℂ, m s = (state x s).lift (freq k) (f s) ∧
      ∀ t, HasDerivAt m (speed x t • ((state x t).rhs (freq k) (m t))) t ∧
        (state x t).lin (freq k) (m t) = 0 ∧ (state x t).f (freq k) (m t) = f t := by
  have db (t : ℝ) := lapse_deriv hx hk t (df t)
  let v : ℝ → ℂ := fun t => gaugeRate (state x t) (freq k) (speed x t) (f t)
  have hd (t : ℝ) : (state x t).denom (freq k) ≠ 0 :=
    (tilt (vi (orbit x t))).denom_ne k hk
  have hv : Continuous v := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hN := (state_N hx t).continuousAt
    have hh : ContinuousAt (fun u => (state x u).h) t := continuousAt_const
    have hD : ContinuousAt (fun u => (state x u).denom (freq k)) t :=
      continuousAt_const.add (hh.mul ((hN.div_const 2).sub continuousAt_const))
    exact (speed_cont hx t).mul ((hN.mul (db t).continuousAt).div hD (hd t))
  let r : ℝ → ℂ := fun t => ∫ u in s..t, v u
  have dr (t : ℝ) : HasDerivAt r (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable s t)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
  refine ⟨fun t => (state x t).lift (freq k) (f t) + r t • (state x t).line (freq k),
    ?_, fun t => ⟨?_, restored_constraints hx hk t (r t) (f t)⟩⟩
  · simp [r]
  · have hlift : HasDerivAt (fun u => (state x u).lift (freq k) (f u))
        (speed x t • (state x t).rhs (freq k) ((state x t).lift (freq k) (f t)) -
          v t • (state x t).line (freq k)) t :=
      ((df t).prodMk ((db t).prodMk (hasDerivAt_const t (0 : ℂ)))).congr_deriv
        (lift_rate _ _ _ _ (hd t))
    apply (hlift.add ((dr t).smul (state_line hx (freq k) t))).congr_deriv
    rw [sub_add_add_cancel, rhs_add_line, smul_add, smul_comm (r t)]

end Repeated
