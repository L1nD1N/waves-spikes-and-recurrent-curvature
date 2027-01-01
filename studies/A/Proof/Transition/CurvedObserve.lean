module
public import Transition.CurvedMatch
public import Transition.CurvedContinuity
public import Transition.CurvedCuts
public import Transition.CurvedWave
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Filter Set
open scoped Real Topology

/-! # Comparison of all three observations on the same wave

Fix the incident argument to one half. For a fixed finite window
the measurements converge at each regular cut. The tolerance can
subsequently be chosen as a function of the window. -/

variable {L t ε : ℝ} {x : ℕ → Trial} {l : Filter ℕ}

def mode (L : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) (t : ℝ) : Aug ℂ :=
  Uniform.pack.symm (P t (initial L (Weyl.frequency L) (B (-L))))

def signal (s : Weyl.Degree) (L : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) (t : ℝ) : ℂ :=
  contrast s (B t) (Weyl.frequency L) (mode L B P t)

def localSignal (L : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) (t : ℝ) : ℂ :=
  gradient .quad (B t) (Weyl.frequency L) (mode L B P t)

def scale (L : ℝ) : ℝ := (Weyl.frequency L)^(1/4:ℝ)

theorem freq_pos (L : ℝ) : 0 < Weyl.frequency L := by
  unfold Weyl.frequency
  positivity

theorem signal_limit (s : Weyl.Degree) (hL : 0 ≤ L)
    (h : ∀ᶠ i in l, Fits (3/2) L (x i))
    (hη : Tendsto (fun n => (x n).η) l (𝓝 0))
    (hκ : ∀ᶠ i in l, (x i).k = Weyl.frequency L)
    (ht : t ∈ Icc (-L) L) (hr : Weyl.RegularAt t) :
    (∀ᶠ i in l, Regular (cut L (x i) t)) ∧
    Tendsto (fun i => signal s L (cut L (x i)) (x i).P t) l
      (𝓝 (Weyl.measured s (Weyl.frequency L) t : ℂ)) ∧
    Tendsto (fun i => gradient s (cut L (x i) t) (Weyl.frequency L)
      (mode L (cut L (x i)) (x i).P t)) l
      (𝓝 (Weyl.gradient s (Weyl.frequency L) t : ℂ)) := by
  have hs : 1 - (ref (3/2) t).e^2 ≠ 0 := by simp [ref,Base.e]
  have hw := wave_limit hL (freq_pos L) h hη hκ ht
  have hc : Continuous Uniform.pack.symm :=
    Uniform.pack.symm.toLinearMap.continuous_of_finiteDimensional
  have hv := (hc.tendsto _).comp hw
  have hclose : ∀ᶠ i in l, Clock.Close (3/2) (3/2) L (x i).η (x i).A (x i).R :=
    h.mono fun _ H => H.near
  have hp := tendsto_point_matched hclose hη ht
  have H := contrast_limit (a := fun n => cut L (x n) t)
    (v := fun n => mode L (cut L (x n)) (x n).P t)
    traces_smooth hs (regular_ref hr) hp hv s (Weyl.frequency L)
  rw [contrast_ref s (freq_pos L),gradient_ref s (freq_pos L)] at H
  exact H

structure Cuts (L : ℝ) : Prop where
  length : 0 ≤ L
  within : mid L ∈ Icc (-L) L
  entry : Weyl.RegularAt (-L)
  exit : Weyl.RegularAt L
  early : Weyl.RegularAt (mid L)
  nonzero : ∀ s, Weyl.measured s (Weyl.frequency L) (-L) ≠ 0

theorem eventual_cuts : ∀ᶠ L in atTop, Cuts L := by
  filter_upwards [cuts] with L H
  obtain ⟨hl,hm,hi,ho,he,hn⟩ := H
  exact ⟨hl,hm,hi,ho,he,hn⟩

def ratio (s : Weyl.Degree) (L : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) :=
  signal s L B P L / signal s L B P (-L)

def refRatio (s : Weyl.Degree) (L : ℝ) :=
  Weyl.measured s (Weyl.frequency L) L / Weyl.measured s (Weyl.frequency L) (-L)

/-- Accuracy is demanded in the ratios and in the two gradient tests.
The entry amplitudes are kept as well to test the denominators. -/
structure Observed (L ε : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) : Prop where
  entry : Regular (B (-L))
  exit : Regular (B L)
  early : Regular (B (mid L))
  nonzero : ∀ s, signal s L B P (-L) ≠ 0
  input : ∀ s, ‖signal s L B P (-L) - (Weyl.measured s (Weyl.frequency L) (-L) : ℂ)‖ < ε
  relative : ∀ s, ‖ratio s L B P - (refRatio s L : ℂ)‖ < ε
  incident : ‖localSignal L B P (-L) - (Weyl.gradient .quad (Weyl.frequency L) (-L) : ℂ)‖ < ε
  amplified : ‖(scale L : ℂ) * localSignal L B P (mid L) -
    ((scale L * Weyl.gradient .quad (Weyl.frequency L) (mid L) : ℝ) : ℂ)‖ < ε

private theorem abs_error {u : ℕ → ℂ} {y : ℂ} (h : Tendsto u l (𝓝 y))
    (hε : 0 < ε) : ∀ᶠ n in l, ‖u n - y‖ < ε := by
  simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp h ε hε

theorem eventually_observed (hc : Cuts L) (hε : 0 < ε)
    (h : ∀ᶠ i in l, Fits (3/2) L (x i))
    (hη : Tendsto (fun n => (x n).η) l (𝓝 0))
    (hκ : ∀ᶠ i in l, (x i).k = Weyl.frequency L) :
    ∀ᶠ n in l, Observed L ε (cut L (x n)) (x n).P := by
  have hi (s) := signal_limit s hc.length h hη hκ
    (left_mem_Icc.mpr (neg_le_self hc.length)) hc.entry
  have ho (s) := signal_limit s hc.length h hη hκ
    (right_mem_Icc.mpr (neg_le_self hc.length)) hc.exit
  have hm := signal_limit .quad hc.length h hη hκ hc.within hc.early
  have pair (s : Weyl.Degree) : ∀ᶠ n in l,
      signal s L (cut L (x n)) (x n).P (-L) ≠ 0 ∧
      ‖signal s L (cut L (x n)) (x n).P (-L) -
        (Weyl.measured s (Weyl.frequency L) (-L) : ℂ)‖ < ε ∧
      ‖ratio s L (cut L (x n)) (x n).P - (refRatio s L : ℂ)‖ < ε := by
    have hn := Complex.ofReal_ne_zero.mpr (hc.nonzero s)
    have ht := (ho s).2.1.div (hi s).2.1 hn
    rw [← Complex.ofReal_div] at ht
    exact ((hi s).2.1.eventually_ne hn).and
      ((abs_error (hi s).2.1 hε).and (abs_error ht hε))
  have hg := hm.2.2.const_mul (scale L : ℂ)
  rw [← Complex.ofReal_mul] at hg
  filter_upwards [(hi .quad).1,(ho .quad).1,hm.1,pair .quad,pair .cube,
    abs_error (hi .quad).2.2 hε,abs_error hg hε] with n i o a q c g g'
  exact ⟨i,o,a,fun s => by cases s; exact q.1; exact c.1,
    fun s => by cases s; exact q.2.1; exact c.2.1,
    fun s => by cases s; exact q.2.2; exact c.2.2,g,g'⟩

theorem observation_radius (hc : Cuts L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Trial, Fits (3/2) L x → x.η ≤ δ → x.k = Weyl.frequency L →
      Observed L ε (cut L x) x.P := by
  by_contra hn
  push Not at hn
  choose x h hx hk hn' using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have he : Tendsto (fun n => (x n).η) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h n).near.nonneg) hx tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i,hi⟩ := (eventually_observed hc hε (x := x)
    (Eventually.of_forall h) he (Eventually.of_forall hk)).exists
  exact hn' i hi

end Transition.Curved
