module
public import Transition.CurvedWindow
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Filter Set
open scoped Real Topology

/-! # The two signed contrasts and the local gradient on actual modes -/

variable {L e : ℕ → ℝ} {B : ℕ → ℝ → Base ℝ} {P : ℕ → ℝ → Uniform.Op}

structure Outcomes (L : ℕ → ℝ) (B : ℕ → ℝ → Base ℝ) (P : ℕ → ℝ → Uniform.Op) : Prop where
  input : ∀ s, Tendsto (fun n => signal s (L n) (B n) (P n) (-(L n)))
    atTop (𝓝 (entryValue s : ℂ))
  input_nonzero : ∀ s, entryValue s ≠ 0
  ratios : ∀ s, Tendsto (fun n => ratio s (L n) (B n) (P n)) atTop (𝓝 (Weyl.raw s : ℂ))
  gains : ∀ᶠ n in atTop,
    ‖signal .quad (L n) (B n) (P n) (L n)‖ < ‖signal .quad (L n) (B n) (P n) (-(L n))‖ ∧
    8*‖signal .cube (L n) (B n) (P n) (-(L n))‖ < ‖signal .cube (L n) (B n) (P n) (L n)‖
  incident : Tendsto (fun n => localSignal (L n) (B n) (P n) (-(L n)))
    atTop (𝓝 ((2/37*entryValue .quad : ℝ) : ℂ))
  incident_nonzero : 2/37*entryValue .quad ≠ 0
  amplified : Tendsto (fun n => (scale (L n) : ℂ)*localSignal (L n) (B n) (P n) (mid (L n)))
    atTop (𝓝 ((-(2960/2197) : ℝ) : ℂ))
  divergent : Tendsto (fun n => ‖localSignal (L n) (B n) (P n) (mid (L n))‖) atTop atTop

private theorem from_error {v : ℕ → ℂ} {u : ℕ → ℝ} {a : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 a))
    (h : ∀ n, ‖v n - (u n : ℂ)‖ < e n) : Tendsto v atTop (𝓝 (a : ℂ)) := by
  have hd : Tendsto (fun n => v n - (u n : ℂ)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (h n).le) he
  simpa only [sub_add_cancel,zero_add] using hd.add hu.ofReal

theorem scale_small (hL : Tendsto L atTop atTop) :
    Tendsto (fun n => scale (L n)) atTop (𝓝[>] 0) := by
  have hs := (tendsto_nhdsWithin_iff.mp
    (Weyl.parameter_limit.comp (mid_limit.comp hL))).1.pow 5
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ =>
    Real.rpow_pos_of_pos (freq_pos _) _⟩
  simpa only [Function.comp_def,zero_pow (by decide : 5 ≠ 0),scale,mid_power] using hs

theorem gradient_unbounded {u : ℕ → ℂ} (hL : Tendsto L atTop atTop)
    (hu : Tendsto (fun n => (scale (L n) : ℂ) * u n)
      atTop (𝓝 ((-(2960/2197) : ℝ) : ℂ))) :
    Tendsto (fun n => ‖u n‖) atTop atTop := by
  have hz : 0 < ‖((-(2960/2197) : ℝ) : ℂ)‖ := by norm_num
  have H := Tendsto.pos_mul_atTop hz hu.norm (tendsto_inv_nhdsGT_zero.comp (scale_small hL))
  refine H.congr fun n => ?_
  have hp : 0 < scale (L n) := Real.rpow_pos_of_pos (freq_pos _) _
  rw [Function.comp_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  field_simp

theorem outcomes (hL : Tendsto L atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ n, Observed (L n) (e n) (B n) (P n)) : Outcomes L B P := by
  have hr (s : Weyl.Degree) : Tendsto (fun n => ratio s (L n) (B n) (P n))
      atTop (𝓝 (Weyl.raw s : ℂ)) :=
    from_error he ((Weyl.measured_limit s).comp hL) (fun n => (h n).relative s)
  have hg : Tendsto (fun n => (scale (L n) : ℂ)*localSignal (L n) (B n) (P n) (mid (L n)))
      atTop (𝓝 ((-(2960/2197) : ℝ) : ℂ)) :=
    from_error he (gradient_limit.comp hL) (fun n => (h n).amplified)
  refine ⟨fun s => from_error he ((entry_limit s).comp hL) (fun n => (h n).input s),
    entryValue_ne,hr,?_,from_error he ((entry_gradient_limit .quad).comp hL)
      (fun n => (h n).incident),entry_gradient_ne .quad,hg,gradient_unbounded hL hg⟩
  have hq := (hr .quad).norm
  have hc := (hr .cube).norm
  rw [Complex.norm_real,Real.norm_eq_abs] at hq hc
  filter_upwards [hq.eventually_lt_const Weyl.raw_gains.1,
    hc.eventually (lt_mem_nhds Weyl.raw_gains.2)] with n q c
  rw [ratio,norm_div,div_lt_iff₀ (norm_pos_iff.mpr ((h n).nonzero .quad)),one_mul] at q
  rw [ratio,norm_div,lt_div_iff₀ (norm_pos_iff.mpr ((h n).nonzero .cube))] at c
  exact ⟨q,c⟩

end Transition.Curved
