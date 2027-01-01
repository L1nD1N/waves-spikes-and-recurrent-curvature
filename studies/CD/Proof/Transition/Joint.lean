module
public import Transition.JointRanges

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter
open scoped Matrix Real Topology

/-! Simultaneous frequency-uniform convergence for the reference transfer.
Here m is an arbitrary fixed positive real. No estimates on Bessel
functions or matrix limits are hypotheses of the existence theorem. -/

variable {m ε : ℝ} {b : ℝ → Frame}

def Small (ε : ℝ) (M : Mat) : Prop := ∀ i j, |M i j| < ε

theorem small_of_limit {l : Filter ℕ} {u : ℕ → Mat}
    (hu : Tendsto u l (𝓝 0)) (hε : 0 < ε) : ∀ᶠ n in l, Small ε (u n) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have hh : Tendsto (fun n => u n i j) l (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu i) j
  simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hh ε hε

theorem uniform_weighted (h : Basis m b) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ κ : ℝ, 0 < κ → Small ε (error m b κ L) := by
  apply uniform_of_sequences (fun κ _ => 0 < κ) (fun κ L => Small ε (error m b κ L))
  intro f L κ hL hk
  apply small_of_limit _ hε
  rcases (Ultrafilter.eventually_or (f := f) (p := fun i => κ i ≤ 1) (q := fun i => 1 ≤ κ i)).mp
    (Eventually.of_forall (fun n => le_total (κ n) 1)) with hs|hs
  · exact (low_range h hL hk hs).1
  · exact high h hL hs

theorem uniform_crossover (h : Basis m b) (hε : 0 < ε) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ κ : ℝ, 0 < κ ∧ κ ≤ 1 →
      Small ε (scaledAt m b κ L - law m b (zin κ L)) := by
  apply uniform_of_sequences (fun κ _ => 0 < κ ∧ κ ≤ 1)
    (fun κ L => Small ε (scaledAt m b κ L - law m b (zin κ L)))
  intro f L κ hL hk
  exact small_of_limit (low_range h hL (hk.mono fun _ h => h.1)
    (hk.mono fun _ h => h.2)).2 hε

/-- A common frame works for every wavelength. The last conjunct
records the failure of unweighted convergence even on an explicit sequence. -/
theorem one_transition (hm : 0 < m) :
    ∃ b : ℝ → Frame, Basis m b ∧
      (∀ ε > (0:ℝ), ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ κ : ℝ, 0 < κ →
        Small ε (error m b κ L) ∧
        (κ ≤ 1 → Small ε (scaledAt m b κ L - law m b (zin κ L)))) ∧
      (let k := fun n : ℕ => Real.exp (-2 * (n : ℝ))
       Tendsto (fun n : ℕ => scattering m (k n) 0 b n n *ᵥ basis 2) atTop (𝓝 0) ∧
       ¬ Tendsto (fun n : ℕ => scattering m (k n) 0 b n n - columns (kasner m (k n)))
         atTop (𝓝 0)) := by
  obtain ⟨b,hb⟩ := exists_basis hm
  refine ⟨b,hb,?_,(unweighted_sequence hb).2⟩
  intro ε hε
  obtain ⟨a,ha⟩ := uniform_weighted hb hε
  obtain ⟨d,hd⟩ := uniform_crossover hb hε
  refine ⟨max a d,fun L hL κ hk => ?_⟩
  exact ⟨ha L (le_trans (le_max_left _ _) hL) κ hk,
    fun hs => hd L (le_trans (le_max_right _ _) hL) κ ⟨hk,hs⟩⟩

end Transition.Joint
