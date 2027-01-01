import Transition

set_option pp.universes false
set_option pp.funBinderTypes true

#check Transition.Areal.area_vacuum_of_initial_constraints
#check Transition.Tilt.VI.on_shell
#check Transition.Tilt.VI.four_mode
#check Transition.Tilt.VI.matched_augmented
#check Transition.Clock.of_center_sharp
#check Transition.Uniform.taub_transfer_bound
#check Transition.Wall.taub_fundamental
#check Transition.Normalization.one_transition
#check Transition.Normalization.match_iff
#check Transition.Crossover.low_x_basis
#check Transition.Wave.one_pass
#check Transition.PhysicalGain.exists_gain_center
#check Transition.Counterfactual.strict_excess
#check Transition.Weyl.one_pass
#check Transition.Weyl.one_pass_local

#check Transition.Uniform.exists_transfer_center
#check Transition.InteriorSeed.exists_seed
#check Transition.Clock.Evolution.onShell
#check Transition.Joint.one_transition
#check Transition.Passage.preserves
#check Transition.Passage.canonical_output
#check Transition.Passage.send_model
#check Transition.Passage.uniform_cuts
#check Transition.Passage.uniform_interior
#check Transition.Passage.one_transition
#check Transition.Passage.along_returns
#check Transition.Passage.interior_counterexample
#check Transition.Interior.one_transition
#check Transition.Interior.along_returns

#check Transition.Passage.Window.common_lift
#check Transition.Passage.experiment_lift
#check Transition.Passage.physical_leading
#check Transition.Passage.leading_interior
#check Transition.Passage.leading_nonzero
#check Transition.Curved.gauss_codazzi
#check Transition.Curved.forms_complex
#check Transition.Curved.interior_contractions
#check Transition.Curved.geometric_variation
#check Transition.Curved.full_lift
#check Transition.Curved.response_shift
#check Transition.Curved.incident_bounds
#check Transition.Curved.one_transition
#check Transition.Curved.along_returns

#print Transition.InteriorSeed.budget
#print Transition.InteriorSeed.Centered
#print Transition.Joint.Basis
#print Transition.Joint.law
#print Transition.Shear.kasner
#print Transition.Passage.Seed
#print Transition.Passage.Visit
#print Transition.Passage.Realized
#print Transition.Passage.Window
#print Transition.Passage.Physical
#print Transition.Passage.Measured
#print Transition.Passage.weight
#print Transition.Passage.Obstruction
#print Transition.Interior.Result
#print Transition.Curved.Result
#print Transition.Curved.Experiment
#print Transition.Curved.Outcomes
#print Transition.Passage.Translation
#print Transition.Passage.Lifted
#print Transition.Passage.leadingEntry

/- These expressions check the quantifier order against independent
   type signatures. This file is a consumer, never a proof dependency. -/
open Transition Filter
open scoped Matrix Real Topology

example {m : ℝ} (hm : 0 < m) :
    ∃ b : ℝ → Shear.Frame, Joint.Basis m b ∧
      ∀ ε > (0:ℝ), ∃ L₀ ≥ 0, ∀ L ≥ L₀, ∃ σ > 0,
        (∃ q, Passage.Seed m σ q) ∧
        (∀ q, Passage.Seed m σ q → ∃ A R, Passage.Window m L ε b q A R) ∧
        (∀ q A, Passage.Visit m q A → InteriorSeed.budget m q ≤ σ →
          Clock.Evolution L A → ∃ R, Passage.Window m L ε b q A R) :=
  Passage.one_transition hm

example {m κ L ε : ℝ} {b : ℝ → Shear.Frame} {q : Tilt.VI}
    {A : ℝ → Tilt.Base ℝ} {R : ℝ → ℝ} (hw : Passage.Window m L ε b q A R) (hk : 0 < κ) :
    let B := Clock.matched L A R
    ∃ P : ℝ → Uniform.Op,
      IsTransfer (Uniform.full B (fun t => Real.exp (-t)) κ) P (-L) L ∧
      (∀ i j, ‖(min 1 (κ^m))^2 •
        (Passage.transfer m κ L b (B (-L)) (B L) (P L) (Shear.basis j) i -
         (Shear.columns (Shear.kasner m κ) i j : ℂ))‖ < ε) ∧
      (κ ≤ 1 → ∀ i j, ‖Passage.scaledTransfer m κ L b (B (-L)) (B L) (P L) (Shear.basis j) i -
        (Joint.law m b (Shear.zin κ L) i j : ℂ)‖ < ε) := by
  obtain ⟨P,hP⟩ := hw.waves κ hk
  exact ⟨P,hP.solves,hP.comparison⟩

example {L : ℕ → ℝ} (h : Tendsto L atTop atTop) (hn : ∀ n, 0 ≤ L n) :
    ∃ (q : ℕ → Tilt.VI) (a : ℕ → ℝ → Tilt.Base ℝ) (R : ℕ → ℝ → ℝ) (U : ℕ → ℝ → Gain.Op),
      (∀ n, Interior.Window (L n) (q n) (a n) (R n) ∧ (q n).twist 1 1 1 ≠ 0 ∧
        Interior.RegularWindow (L n) (a n)) ∧ Interior.Result L a R U :=
  Interior.one_transition L h hn

example :
    ∃ (L e : ℕ → ℝ) (b : ℝ → Shear.Frame) (Q : ℕ → Tilt.VI)
        (A : ℕ → ℝ → Tilt.Base ℝ) (R : ℕ → ℝ → ℝ) (P : ℕ → ℝ → Uniform.Op),
      Joint.Basis (3/2) b ∧ Curved.Result L e b Q A R P ∧
      let D := fun n => Clock.matched (L n) (A n) (R n)
      (∀ n, ∃ φ v p w, Passage.Translation (L n) (fun t => (D n t).toComplex) φ ∧
        Passage.Lifted (L n) (Weyl.frequency (L n)) (fun t => (D n t).toComplex) φ
          (Curved.mode (L n) (D n) (P n)) v p w) ∧
      (∀ᶠ n in atTop,
        ‖Curved.signal .quad (L n) (D n) (P n) (L n)‖ <
          ‖Curved.signal .quad (L n) (D n) (P n) (-(L n))‖ ∧
        8 * ‖Curved.signal .cube (L n) (D n) (P n) (-(L n))‖ <
          ‖Curved.signal .cube (L n) (D n) (P n) (L n)‖) ∧
      Tendsto (fun n => (Curved.scale (L n) : ℂ) *
        Curved.localSignal (L n) (D n) (P n) (Curved.mid (L n))) atTop (𝓝 (-(2960/2197))) ∧
      Tendsto (fun n => ‖Curved.localSignal (L n) (D n) (P n) (Curved.mid (L n))‖)
        atTop atTop := by
  obtain ⟨L,e,b,Q,A,R,P,hb,h⟩ := Curved.one_transition
  exact ⟨L,e,b,Q,A,R,P,hb,h,fun n => Passage.experiment_lift (h.actual n),
    h.limits.gains,by simpa using h.limits.amplified,h.limits.divergent⟩
