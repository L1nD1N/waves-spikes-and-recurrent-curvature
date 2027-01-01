module
public import Transition.CurvedLimits
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Filter Set InteriorSeed
open scoped Real Topology

/-! # Interior curvature experiments

The input, the observation clocks and the physical six-component
solution are common to the two invariant ratios. The intermediate
cut for the local gradient is inside that same window. No limit of
a wave on successive visits is assumed. -/

variable {b : ℝ → Shear.Frame} {L e : ℕ → ℝ} {Q : ℕ → VI}
    {A : ℕ → ℝ → Base ℝ} {R : ℕ → ℝ → ℝ} {P : ℕ → ℝ → Uniform.Op}

structure Result (L e : ℕ → ℝ) (b : ℝ → Shear.Frame) (Q : ℕ → VI)
    (A : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ) (P : ℕ → ℝ → Uniform.Op) : Prop where
  length : Tendsto L atTop atTop
  precision : Tendsto e atTop (𝓝 0)
  small : Tendsto (fun n => budget (3/2) (Q n)) atTop (𝓝 0)
  actual : ∀ n, Experiment (L n) (e n) b (Q n) (A n) (R n) (P n)
  limits : Outcomes L (fun n => Clock.matched (L n) (A n) (R n)) P

theorem experiment_result (hl : Tendsto L atTop atTop) (he : Tendsto e atTop (𝓝 0))
    (hz : Tendsto (fun n => budget (3/2) (Q n)) atTop (𝓝 0))
    (hw : ∀ n, Experiment (L n) (e n) b (Q n) (A n) (R n) (P n)) :
    Result L e b Q A R P :=
  ⟨hl,he,hz,hw,outcomes hl he (fun n => (hw n).readings)⟩

/-- Cut lengths and center tolerances can be fixed before the
background is specified. -/
theorem plan (hb : Joint.Basis (3/2) b) (he : ∀ n, 0 < e n) :
    ∃ L : ℕ → ℝ, Tendsto L atTop atTop ∧ ∀ n, Cuts (L n) ∧ Prepared (3/2) (L n) (e n) b := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 eventual_cuts
  choose D _ hD using fun n => prepare hb (he n)
  let L : ℕ → ℝ := fun n => max (n:ℝ) (max r (D n))
  have hl (n : ℕ) : (n:ℝ) ≤ L n := le_max_left _ _
  refine ⟨L,tendsto_atTop_mono hl tendsto_natCast_atTop_atTop,fun n => ?_⟩
  have H : max r (D n) ≤ L n := le_max_right _ _
  exact ⟨hr _ ((le_max_left _ _).trans H),hD n _ ((le_max_right _ _).trans H)⟩

/-- Interior existence with both constraints and nonzero twist,
without using the separate recurrence theorem. -/
theorem one_transition :
    ∃ (L e : ℕ → ℝ) (b : ℝ → Shear.Frame) (Q : ℕ → VI)
        (A : ℕ → ℝ → Base ℝ) (R : ℕ → ℝ → ℝ) (P : ℕ → ℝ → Uniform.Op),
      Joint.Basis (3/2) b ∧ Result L e b Q A R P := by
  let e := fun n : ℕ => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have ht : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨b,hb⟩ := Joint.exists_basis (by norm_num : (0:ℝ) < 3/2)
  obtain ⟨L,hl,h⟩ := plan hb he
  have H (n : ℕ) : ∃ q A R P, budget (3/2) q ≤ e n ∧ Experiment (L n) (e n) b q A R P := by
    obtain ⟨σ,hσ,_,hw,_⟩ := sufficient hb (he n) (h n).1 (h n).2
    obtain ⟨q,hq⟩ := seed_exists hb.pos (lt_min hσ (he n))
    obtain ⟨A,R,P,hP⟩ := hw q ⟨hq.center,hq.rpos,hq.apos,hq.small.trans (min_le_left _ _)⟩
    exact ⟨q,A,R,P,hq.small.trans (min_le_right _ _),hP⟩
  choose Q A R P hz hw using H
  exact ⟨L,e,b,Q,A,R,P,hb,experiment_result hl ht
    (squeeze_zero (fun n => (hw n).window.center.centered.budget_nonneg) hz ht) hw⟩

/-- On prescribed visits, the result is obtained on a strictly later
subsequence of those same evolutions. The rate-free hypotheses concern
only the normalized background and compact interval coverage. -/
theorem along_returns (he : ∀ n, 0 < e n) (ht : Tendsto e atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, Visit (3/2) (Q j) (A j))
    (hz : Tendsto (fun j => budget (3/2) (Q j)) atTop (𝓝 0))
    (hc : ∀ D ≥ (0:ℝ), ∀ᶠ j in atTop, Clock.Evolution D (A j)) :
    ∃ (k : ℕ → ℕ) (L : ℕ → ℝ) (b : ℝ → Shear.Frame)
        (R : ℕ → ℝ → ℝ) (P : ℕ → ℝ → Uniform.Op),
      StrictMono k ∧ Joint.Basis (3/2) b ∧
        Result L e b (fun n => Q (k n)) (fun n => A (k n)) R P := by
  obtain ⟨b,hb⟩ := Joint.exists_basis (by norm_num : (0:ℝ) < 3/2)
  obtain ⟨L,hl,h⟩ := plan hb he
  choose δ hd H using fun n => experiment_radius hb (he n) (h n).1 (h n).2
  obtain ⟨k,R,η,hk,hk'⟩ := background_along_returns hb.pos (fun n => (h n).1.length)
    hd hv hz (fun n => hc _ (h n).1.length)
  have HH (n : ℕ) : ∃ P, Experiment (L n) (e n) b (Q (k n)) (A (k n)) (R n) P := by
    obtain ⟨hv',hs,_,_,hη,hc',hε⟩ := hk' n
    exact H n hv' hs hη hc' hε
  choose P hP using HH
  exact ⟨k,L,b,R,P,hk,hb,experiment_result hl ht (hz.comp hk.tendsto_atTop) hP⟩

end Transition.Curved
