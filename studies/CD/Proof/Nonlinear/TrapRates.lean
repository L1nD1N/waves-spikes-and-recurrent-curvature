module
public import Nonlinear.TrapPoint

@[expose] public section
noncomputable section
namespace Nonlinear.Trap
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter
open scoped Topology

variable {d : Data} {s t δ : ℝ}

theorem deriv_score (hh0 : hh (orbit d.val t) ≠ 0) :
    HasDerivAt (fun s => score (orbit d.val s)) (speed (orbit d.val t)) t := by
  have ha := (Free.sector d t).2.1
  have dh := Growth.derivH (orbit_path _) ha
  have ds := derivS (orbit_path _) ha
  apply ((((dh.pow 2).const_add 4).mul (ds.div dh hh0)).sub_const 4).congr_deriv
  simp only [speed, score, ratio, rho_eq ha, Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

def pitch (q : State) : ℝ := 2 * ee q * (2 - 4 * ratio q)

theorem deriv_square (hh0 : hh (orbit d.val t) ≠ 0) :
    HasDerivAt (fun s => hh (orbit d.val s) ^ 2)
      (pitch (orbit d.val t) * hh (orbit d.val t) ^ 2) t := by
  apply ((Growth.derivH (orbit_path _) (Free.sector d t).2.1).pow 2).congr_deriv
  rw [← ratio_mul hh0,pitch]
  ring

theorem deriv_r2 (d : Data) (t : ℝ) :
    HasDerivAt (fun s => orbit d.val s 2 ^ 2)
      (-2 * dm (orbit d.val t) * orbit d.val t 2 ^ 2) t := by
  apply (((orbit_path d.val).at_i t 2).pow 2).congr_deriv
  simp [field,dm]
  ring

theorem deriv_margin (d : Data) (t : ℝ) :
    HasDerivAt (fun s => zz (orbit d.val s) - 10 * Bsq (orbit d.val s))
      (2 * radial (orbit d.val t) * zz (orbit d.val t) + 6 * orbit d.val t 2 ^ 2 -
      3 * Bsq (orbit d.val t) + 20 * du (orbit d.val t) * Bsq (orbit d.val t)) t := by
  apply ((derivZ (orbit_path d.val)).sub
    ((derivBsq (orbit_path d.val) (Free.sector d t).2.1).const_mul 10)).congr_deriv
  ring

/-- An elementary integrating factor on a possibly half-open control interval. -/
theorem compare {f : ℝ → ℝ} {a : ℝ} (ht : 0 ≤ t)
    (hc : Continuous f)
    (hd : ∀ s ∈ Ioo 0 t, ∃ v, HasDerivAt f v s ∧ v ≤ a * f s) :
    f t ≤ f 0 * Real.exp (a*t) := by
  let g (s : ℝ) := f s * Real.exp (-(a*s))
  have hg (s : ℝ) (hs : s ∈ Ioo 0 t) :
      ∃ v, HasDerivAt g v s ∧ v ≤ 0 := by
    obtain ⟨v,hv,hle⟩ := hd s hs
    refine ⟨_, hv.mul (((hasDerivAt_id' s).const_mul a).neg.exp), ?_⟩
    simp only [mul_one,Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(a*s))).le]
  have hanti : AntitoneOn g (Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (show Continuous g by unfold g; fun_prop).continuousOn
    · rw [interior_Icc]
      exact fun s hs => (hg s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨v,hv,hle⟩ := hg s hs
      rw [hv.deriv]
      exact hle
  have h := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  simpa only [g, Real.exp_neg, ← div_eq_mul_inv, mul_zero, neg_zero, Real.exp_zero, div_one,
    div_le_iff₀ (Real.exp_pos _)] using h

end Nonlinear.Trap
