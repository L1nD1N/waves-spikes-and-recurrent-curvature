module
public import Transition.Passage
public import Transition.PassageThird
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set InteriorSeed
open scoped Matrix Real Topology

/-! # The obstruction on interior windows

The example uses a unit coefficient column, not a local metric norm.
The family of windows is selected before the frequency sequence.
The contradiction to unweighted convergence applies to any sequence
with vanishing entry argument on these windows. -/

variable {m : ℝ} {b : ℝ → Frame} {L κ e : ℕ → ℝ}
  {B : ℕ → ℝ → Base ℝ} {P : ℕ → ℝ → Uniform.Op}

def Third (m κ L : ℝ) (b : ℝ → Frame) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) :=
  transfer m κ L b (B (-L)) (B L) (P L) (basis 2)

theorem physical_third (hb : Joint.Basis m b) (hL : Tendsto L atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hk : ∀ n, 0 < κ n)
    (hx : Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0))
    (hP : ∀ n, Physical m (κ n) (L n) (e n) b (B n) (P n)) :
    Tendsto (fun n => Third m (κ n) (L n) b (B n) (P n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖Third m (κ n) (L n) b (B n) (P n) -
      colored (columns (kasner m (κ n)) *ᵥ basis 2)‖) atTop (𝓝 1) := by
  have hs : ∀ᶠ n in atTop, κ n ≤ 1 := by
    filter_upwards [hL.eventually (eventually_ge_atTop 0),
      (tendsto_nhdsWithin_iff.mp hx).1.eventually_le_const zero_lt_one] with n hl hz
    exact (le_mul_of_one_le_right (hk n).le (Real.one_le_exp hl)).trans hz
  have H (i : Fin 4) : Tendsto (fun n => scaledTransfer m (κ n) (L n) b
      (B n (-(L n))) (B n (L n)) (P n (L n)) (basis 2) i -
      (Joint.law m b (zin (κ n) (L n)) i 2 : ℂ)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    exact squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (hs.mono fun n ht => ((hP n).comparison.2 ht i 2).le) he
  have ht := third_column (a := fun n => B n (-(L n))) (d := fun n => B n (L n))
    (P := fun n => P n (L n)) hb hL hk hx H
  have hd (n : ℕ) : Third m (κ n) (L n) b (B n) (P n) =
      send false m (κ n) (B n (-(L n))) (B n (L n))
        (b (zin (κ n) (L n))) (b (zout (κ n) (L n))) (P n (L n)) (basis 2) :=
    (hP n).direct _ _ _ _
  simp only [hd]
  exact ⟨ht.1,third_error_norm ht.2⟩

def Obstruction (m : ℝ) (b : ℝ → Frame) (L e : ℕ → ℝ)
    (A : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ) : Prop :=
  ∀ κ : ℕ → ℝ, (∀ n, 0 < κ n) →
    Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0) →
    ∃ P : ℕ → ℝ → Uniform.Op,
      (∀ n, Physical m (κ n) (L n) (e n) b (Clock.matched (L n) (A n) (R n)) (P n)) ∧
      Tendsto (fun n => Third m (κ n) (L n) b (Clock.matched (L n) (A n) (R n)) (P n))
        atTop (𝓝 0) ∧
      Tendsto (fun n => ‖Third m (κ n) (L n) b (Clock.matched (L n) (A n) (R n)) (P n) -
        colored (columns (kasner m (κ n)) *ᵥ basis 2)‖) atTop (𝓝 1)

theorem obstruction {Q : ℕ → VI} {A : ℕ → ℝ → Base ℝ} {R : ℕ → ℝ → ℝ}
    (hb : Joint.Basis m b) (hL : Tendsto L atTop atTop)
    (he : Tendsto e atTop (𝓝 0)) (hw : ∀ n, Window m (L n) (e n) b (Q n) (A n) (R n)) :
    Obstruction m b L e A R := by
  intro κ hk hx
  choose P hP using fun n => (hw n).waves _ (hk n)
  exact ⟨P,hP,physical_third (B := fun n => Clock.matched (L n) (A n) (R n))
    hb hL he hk hx hP⟩

theorem example_frequency (hL : Tendsto L atTop atTop) :
    ∃ κ : ℕ → ℝ, (∀ n, 0 < κ n) ∧
      Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0) := by
  let k := fun n => Real.exp (-2 * L n)
  have hk (n : ℕ) : 0 < k n := Real.exp_pos _
  refine ⟨k,hk,tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun i => zin_pos (hk i) _⟩⟩
  apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp hL).congr
  intro i
  simp only [Function.comp_apply,zin,k,← Real.exp_add]
  ring_nf

/-- Interior data with vanishing budget. Every wavelength enjoys the
two uniform estimates, yet an unweighted error on a unit column tends
to one in the indicated frequency range. -/
theorem interior_counterexample (hm : 0 < m) :
    ∃ (b : ℝ → Frame) (L e : ℕ → ℝ) (Q : ℕ → VI)
        (A : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ),
      Joint.Basis m b ∧ Tendsto L atTop atTop ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => budget m (Q n)) atTop (𝓝 0) ∧
      (∀ n, Window m (L n) (e n) b (Q n) (A n) (R n)) ∧
      (∃ κ : ℕ → ℝ, (∀ n, 0 < κ n) ∧ Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0)) ∧
      Obstruction m b L e A R := by
  obtain ⟨b,hb,H⟩ := one_transition hm
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose D _ hD using fun n => H (e n) (he n)
  let L : ℕ → ℝ := fun n => max (n:ℝ) (D n)
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_left _ _) tendsto_natCast_atTop_atTop
  have choose_window (n : ℕ) : ∃ q A R,
      budget m q ≤ e n ∧ Window m (L n) (e n) b q A R := by
    obtain ⟨σ,hσ,_,h,_⟩ := hD n (L n) (le_max_right _ _)
    obtain ⟨q,hq⟩ := seed_exists hm (lt_min hσ (he n))
    obtain ⟨A,R,hw⟩ := h q ⟨hq.center,hq.rpos,hq.apos,hq.small.trans (min_le_left _ _)⟩
    exact ⟨q,A,R,hq.small.trans (min_le_right _ _),hw⟩
  choose Q A R hz hw using choose_window
  exact ⟨b,L,e,Q,A,R,hb,hL,ht,
    squeeze_zero (fun n => (hw n).center.centered.budget_nonneg) hz ht,
    hw,example_frequency hL,obstruction hb hL ht hw⟩

end Transition.Passage
