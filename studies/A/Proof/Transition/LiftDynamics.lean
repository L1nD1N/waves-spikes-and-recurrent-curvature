module
public import Transition.LiftPhase
public import Transition.LiftAlgebra
public import Transition.LiftRead
public import Transition.LiftLine

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set Filter

/-! The transfer is initially characterized by right derivatives.
Recover derivatives relative to the **whole cut interval**, then
integrate the missing gauge coefficient with zero initial value. -/

variable {B : ℝ → Base ℂ} {s L : ℝ} {S : Set ℝ} {ω : ℂ}

theorem derivative_closed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v w : ℝ → F} (hL : 0 ≤ L) (hv : ContinuousOn v (Icc (-L) L))
    (hw : ContinuousOn w (Icc (-L) L))
    (hd : ∀ t ∈ Ico (-L) L, HasDerivWithinAt v (w t) (Ici t) t) :
    ∀ t ∈ Icc (-L) L, HasDerivWithinAt v (w t) (Icc (-L) L) t := by
  obtain ⟨r,hc,hz,hr⟩ := integrate_cut hL (-L) hw
  have he (t : ℝ) (ht : t ∈ Icc (-L) L) : v t = r t + v (-L) := by
    have H : Icc (-L) t ⊆ Icc (-L) L := Icc_subset_Icc le_rfl ht.2
    have HH : ∀ u ∈ Ioo (-L) t, HasDerivWithinAt (v-r) ((fun _ : ℝ => (0 : F)) u) (Ioi u) u := by
      intro u hu
      have hh := hd u ⟨hu.1.le,hu.2.trans_le ht.2⟩
      have hx := hr u (H (Ioo_subset_Icc_self hu))
      simpa only [sub_self] using (hh.sub hx.hasDerivWithinAt).mono Ioi_subset_Ici_self
    have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      ht.1 ((hv.sub hc.continuousOn).mono H) HH (continuous_const.intervalIntegrable _ _)
    simp [hz] at he
    exact sub_eq_iff_eq_add'.mp (sub_eq_zero.mp he.symm)
  intro t ht
  exact ((hr t ht).add_const (v (-L))).hasDerivWithinAt.congr he (he t ht)

theorem gauge_parameter {x : ℝ → Aug ℂ} (hL : 0 ≤ L)
    (hj : ∀ t ∈ Icc (-L) L, MatchedJet B t)
    (hd : ∀ t ∈ Icc (-L) L, (B t).denom ω ≠ 0)
    (hx : ContinuousOn x (Icc (-L) L)) :
    ∃ r : ℝ → ℂ, Continuous r ∧ r (-L) = 0 ∧ ∀ t ∈ Icc (-L) L,
      HasDerivAt r (scale B t * ((B t).N * (x t).2.1 / (B t).denom ω)) t := by
  apply integrate_cut hL
  intro t ht
  have h := hj t ht
  have hd' : ContinuousAt (fun u => (B u).denom ω) t :=
    continuousAt_const.add (h.dh.continuousAt.mul
      ((h.dN.continuousAt.div_const 2).sub continuousAt_const))
  exact h.scale_cont.continuousWithinAt.mul
    ((h.dN.continuousAt.continuousWithinAt.mul (hx.snd.fst t ht)).div
      hd'.continuousWithinAt (hd t ht))

private theorem dRep {x : ℝ → Aug ℂ} {z : Aug ℂ} (r : ℂ)
    (dx : HasDerivWithinAt x (r • z) S s) :
    HasDerivWithinAt (fun t => rep (x t)) (r • rep z) S s := by
  have df := (ContinuousLinearMap.fst ℝ (Vec ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivWithinAt s dx
  have dg := (ContinuousLinearMap.snd ℝ (Vec ℂ) (ℂ × ℂ)).hasFDerivAt.comp_hasDerivWithinAt s dx
  have db := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt s dg
  apply (df.prodMk (db.prodMk (hasDerivWithinAt_const s S (0:ℂ)))).congr_deriv
  simp [rep]

theorem restore_deriv {x : ℝ → Aug ℂ} {r : ℝ → ℂ}
    (hd : (B s).denom ω ≠ 0)
    (dx : HasDerivWithinAt x (scale B s • (B s).augRate ω (x s)) S s)
    (dl : HasDerivAt (fun t => (B t).line ω) (scale B s • (B s).lineDot) s)
    (dr : HasDerivAt r (scale B s * ((B s).N * (x s).2.1 / (B s).denom ω)) s) :
    HasDerivWithinAt (fun t => restore (B t) ω (x t) (r t))
      (scale B s • (B s).rhs ω (restore (B s) ω (x s) (r s))) S s := by
  apply ((dRep _ dx).add (dr.smul dl).hasDerivWithinAt).congr_deriv
  rw [← restore_rate _ _ _ _ hd, smul_add, smul_add, smul_comm (r s), mul_smul]
  abel

end Transition.Passage
