module

public import Nonlinear.SeedFields
import Mathlib.Analysis.Calculus.DSlope

/-! Spatial scaling of the transformed field at a return to the frame wall.
All positions are in the group coordinate at a common Hubble time. The
phase identity is exact before taking any limit. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Focus

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter Transition.Tilt
open scoped Topology

variable (x : Bianchi32.Data) (ε t r : ℝ)

/-- Argument of the logarithm in the moving group coordinate. -/
def arg : ℝ := ε * (seedHeight x t * r - seedTwist x t)

/-- The position where the real part of the Ehlers denominator is r times
its imaginary part, whenever the logarithm has positive argument. -/
def ξ : ℝ := Real.log (arg x ε t r) / 4

theorem arg_eq :
    arg x ε t r = seedHeight x t / orbit x t 5 *
      (ε * (r * orbit x t 5 + Real.sqrt 3 / 2 * orbit x t 3)) := by
  have ha := (a_pos (orbit_path x) (orbit_pos x) t).ne'
  unfold arg seedTwist
  field_simp
  ring

/-- At every admissible position the phase is independent of seed and time. -/
theorem phase_eq (hp : 0 < arg x ε t r) :
    Ehlers.phase ε (seedGroupZ x t (ξ x ε t r)) =
      ((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I) := by
  have hξ : Real.exp (-4 * ξ x ε t r) = (arg x ε t r)⁻¹ := by
    rw [ξ, show -4 * (Real.log (arg x ε t r) / 4) = -Real.log (arg x ε t r) by ring,
      Real.exp_neg, Real.exp_log hp]
  let d := Ehlers.den ε (seedGroupZ x t (ξ x ε t r))
  have hd : d.re = r * d.im := by
    simp [d, Ehlers.den, seedGroupZ, hξ, -neg_mul]
    field_simp
    unfold arg
    ring
  have hi : (r : ℂ) + Complex.I ≠ 0 := by
    intro he
    simpa using congrArg Complex.im he
  rw [Ehlers.phase, div_eq_div_iff (Ehlers.den_ne ε (seedGroupZ_pos x t _)) hi]
  unfold d at hd
  apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, hd] <;> ring

variable {α : Type*} {l : Filter α} {T : α → ℝ} {b ε : ℝ}

theorem arg_pos (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0]))
    (hs : 0 < ε * b) (r : ℝ) : ∀ᶠ j in l, 0 < arg x ε (T j) r := by
  have ha : Tendsto (fun j => orbit x (T j) 5) l (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp h 5
  have hb : Tendsto (fun j => orbit x (T j) 3) l (𝓝 b) := by
    simpa using tendsto_pi_nhds.mp h 3
  have hp : 0 < ε * (r * 0 + Real.sqrt 3 / 2 * b) := by
    rw [mul_zero, zero_add, mul_left_comm]
    exact mul_pos (by positivity) hs
  have ht := ((ha.const_mul r).add (hb.const_mul (Real.sqrt 3 / 2))).const_mul ε
  filter_upwards [ht.eventually_const_lt hp] with j hj
  rw [arg_eq]
  exact mul_pos (div_pos (seedHeight_pos x _) (a_pos (orbit_path x) (orbit_pos x) _)) hj

theorem center (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0]))
    (hs : 0 < ε * b) (hw : Tendsto (fun j => seedTwist x (T j)) l (𝓝 0)) :
    Tendsto (fun j => ξ x ε (T j) 0) l atBot := by
  have hz : Tendsto (fun j => arg x ε (T j) 0) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, arg_pos x h hs 0⟩
    simpa [arg] using hw.neg.const_mul ε
  exact (Real.tendsto_log_nhdsGT_zero.comp hz).atBot_div_const (by norm_num : (0 : ℝ) < 4)

theorem phase_eventually
    (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0]))
    (hs : 0 < ε * b) (r : ℝ) :
    ∀ᶠ j in l, Ehlers.phase ε (seedGroupZ x (T j) (ξ x ε (T j) r)) =
      ((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I) :=
  (arg_pos x h hs r).mono fun _ hj => phase_eq x ε _ r hj

/-- The rescaled logarithmic increment extends continuously to zero width,
including when the profile coordinate vanishes. -/
theorem log_scale {a d : α → ℝ} {D : ℝ} (ha : Tendsto a l (𝓝 0))
    (hd : Tendsto d l (𝓝 D)) (hne : ∀ j, a j ≠ 0) :
    Tendsto (fun j => Real.log (1 + a j * d j) / a j) l (𝓝 D) := by
  have hp : Tendsto (fun j => 1 + a j * d j) l (𝓝 1) := by
    simpa using (ha.mul hd).const_add 1
  have hs : Tendsto (dslope Real.log 1) (𝓝 1) (𝓝 1) := by
    have hc := continuousAt_dslope_same.mpr (Real.hasDerivAt_log one_ne_zero).differentiableAt
    simpa only [dslope_same, (Real.hasDerivAt_log one_ne_zero).deriv, inv_one] using hc.tendsto
  have hc : Tendsto (fun j => d j * dslope Real.log 1 (1 + a j * d j)) l (𝓝 D) := by
    simpa only [mul_one, Function.comp_apply] using hd.mul (hs.comp hp)
  refine hc.congr (fun j => ?_)
  rw [eq_div_iff (hne j)]
  have he := sub_smul_dslope Real.log 1 (1 + a j * d j)
  rw [smul_eq_mul, add_sub_cancel_left, Real.log_one, sub_zero] at he
  rw [← he]
  ring

/-- The signed width in the physical group coordinate is set by the
exceptional structure coefficient, the sixth Hubble variable. -/
theorem width (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0]))
    (hs : 0 < ε * b) (r : ℝ) :
    Tendsto (fun j => (ξ x ε (T j) r - ξ x ε (T j) 0) / orbit x (T j) 5)
      l (𝓝 (r / (2 * Real.sqrt 3 * b))) := by
  have ha : Tendsto (fun j => orbit x (T j) 5) l (𝓝 0) := by
    simpa using tendsto_pi_nhds.mp h 5
  have hb : Tendsto (fun j => orbit x (T j) 3) l (𝓝 b) := by
    simpa using tendsto_pi_nhds.mp h 3
  have hb0 := right_ne_zero_of_mul hs.ne'
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  let d := fun j => 2 * r / (Real.sqrt 3 * orbit x (T j) 3)
  have hd : Tendsto d l (𝓝 (2 * r / (Real.sqrt 3 * b))) :=
    tendsto_const_nhds.div (hb.const_mul _) (mul_ne_zero h3 hb0)
  have hp (j : α) := (a_pos (orbit_path x) (orbit_pos x) (T j)).ne'
  have hlim := (log_scale ha hd hp).div_const 4
  rw [show 2 * r / (Real.sqrt 3 * b) / 4 = r / (2 * Real.sqrt 3 * b) by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [arg_pos x h hs r, arg_pos x h hs 0, hb.eventually_ne hb0] with j hr h0 hj
  have he : arg x ε (T j) r / arg x ε (T j) 0 = 1 + orbit x (T j) 5 * d j := by
    rw [div_eq_iff h0.ne', arg_eq, arg_eq]
    unfold d
    field_simp [hp j]
    ring
  unfold ξ
  rw [← he, Real.log_div hr.ne' h0.ne']
  ring

/-- The area gradient remains timelike at these limiting wall data,
so the areal current has a regular limit. -/
theorem seed_U (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0])) :
    Tendsto (fun j => (seedBase x (T j)).U) l (𝓝 ![-1, Real.sqrt 3 * b, 0, 0]) := by
  let q : State := ![0,0,0,b,0,0]
  have hc : ContinuousAt (fun z => (Repeated.vi z).U) q := by
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i <;> simp [Repeated.vi, VI.U, VI.num, VI.delta] <;>
      fun_prop (disch := norm_num [q])
  have he : (Repeated.vi q).U = ![-1, Real.sqrt 3 * b, 0, 0] := by
    funext i
    fin_cases i <;> simp [q, Repeated.vi, VI.U, VI.num, VI.delta, VI.rho] <;> ring
  rw [← he]
  exact hc.tendsto.comp h

theorem continuous_spin (z : ℂ) : Continuous (Ehlers.spin z) := by
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp [Ehlers.spin, Ehlers.V, Ehlers.T] <;> fun_prop

/-- The exact nonlinear transformed solution resolves a rotating profile
across the collapsing interval of group positions. -/
theorem transfer_U (h : Tendsto (fun j => orbit x.val (T j)) l (𝓝 ![0,0,0,b,0,0]))
    (hs : 0 < ε * b) (r : ℝ) :
    Tendsto (fun j => (Ehlers.transfer ε (seedProfile x
      (seedGroupPoint x (T j) (ξ x ε (T j) r)))).U) l
      (𝓝 (Ehlers.spin (((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I))
        ![-1, Real.sqrt 3 * b, 0, 0])) := by
  refine (((continuous_spin _).tendsto _).comp (seed_U x h)).congr' ?_
  filter_upwards [phase_eventually x h hs r] with j hj
  simp only [Function.comp_apply, Ehlers.transfer, seedProfile_group_z, seedProfile_group_U, hj]

end Nonlinear.Focus
