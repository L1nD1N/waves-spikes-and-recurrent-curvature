module
public import Transition.PassageConverge
public import Transition.Joint
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set
open scoped Matrix Real Topology

/-! Compactness at fixed cut length. The small parameter measures
the departure of the background from the reference trajectory. No
continuity in the wave number is required of either propagator. -/

structure Trial where
  η : ℝ
  k : ℝ
  A : ℝ → Base ℝ
  R : ℝ → ℝ
  P : ℝ → Uniform.Op
  Q : ℝ → Uniform.Op

def cut (L : ℝ) (x : Trial) := Clock.matched L x.A x.R

structure Fits (m L : ℝ) (x : Trial) : Prop where
  pos : 0 < x.k
  near : Clock.Close m m L x.η x.A x.R
  bound : Clock.error m L x.η ≤ 1/2
  actual : IsTransfer (Uniform.full (cut L x) (fun t => Real.exp (-t)) x.k) x.P (-L) L
  model : IsTransfer (Uniform.model (Uniform.taub m) (fun t => Real.exp (-t)) x.k) x.Q (-L) L

variable {m L : ℝ} {x : ℕ → Trial} {l : Filter ℕ}

theorem tending_operators (h : ∀ᶠ i in l, Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) l (𝓝 0)) {U : Uniform.Op}
    (hQ : Tendsto (fun i => (x i).Q L) l (𝓝 U)) :
    Tendsto (fun i => (x i).P L) l (𝓝 U) := by
  obtain ⟨C,_,hb⟩ := Clock.transfer m
  have he := tendsto_clock_error m L hη
  have hs : Tendsto (fun i => (x i).P L - (x i).Q L) l (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    have hu := ((he.const_mul C).mul_const (L+L)).mul_const (Real.exp (C*(L+L)))
    simp only [mul_zero,zero_mul] at hu
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [h] with i hi
    exact hb hi.near hi.bound hi.pos.ne' hi.actual hi.model L
      (right_mem_Icc.mpr (neg_le_self hi.near.length))
  simpa only [sub_add_cancel,zero_add] using hs.add hQ

theorem apply_limit {P : ℕ → Uniform.Op} {v : ℕ → Uniform.Space}
    {U : Uniform.Op} {w : Uniform.Space}
    (hP : Tendsto P l (𝓝 U)) (hv : Tendsto v l (𝓝 w)) :
    Tendsto (fun i => P i (v i)) l (𝓝 (U w)) := by
  have hc : Continuous (fun x : Uniform.Op × Uniform.Space => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (U,w)).comp (hP.prodMk_nhds hv)

theorem split_freq {κ : ℕ → ℝ} {f : Ultrafilter ℕ}
    (hk : ∀ᶠ i in (f : Filter ℕ), 0 < κ i) :
    ∃ (hi : Bool) (ξ τ : ℝ), (hi = true → ξ = 1) ∧
      (∀ᶠ i in (f : Filter ℕ), high (κ i) = hi) ∧
      Tendsto (fun i => unitFreq (κ i)) (f : Filter ℕ) (𝓝 ξ) ∧
      Tendsto (fun i => small (κ i)) (f : Filter ℕ) (𝓝 τ) := by
  have hτ : ∀ᶠ i in (f : Filter ℕ), small (κ i) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hk] with i hi
    have h₁ := le_max_left (1:ℝ) (κ i)
    unfold small
    exact ⟨by positivity,div_le_self zero_le_one h₁⟩
  have hξ : ∀ᶠ i in (f : Filter ℕ), unitFreq (κ i) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hk] with i hi
    unfold unitFreq
    exact ⟨by positivity,div_le_one_of_le₀ (le_max_right _ _) (by positivity)⟩
  obtain ⟨τ,_,ht⟩ := Joint.bounded_limit hτ
  obtain ⟨ξ,_,hx⟩ := Joint.bounded_limit hξ
  rcases (Ultrafilter.eventually_or (f := f)
    (p := fun i => 1 ≤ κ i) (q := fun i => κ i < 1)).mp
    (Eventually.of_forall (fun n => le_or_gt 1 (κ n))) with hh|hh
  · refine ⟨true,1,τ,fun _ => rfl,hh.mono (fun _ h => by simp [high,h]),?_,ht⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hk,hh] with i hp hi
    simp [unitFreq,max_eq_right hi,hp.ne']
  · exact ⟨false,ξ,τ,by simp,hh.mono (fun _ h => by simp [high,h.not_ge]),hx,ht⟩

theorem frequency_bounds {κ : ℝ} {hi : Bool} (h : high κ = hi) :
    (hi = true → 1 ≤ κ) ∧ (hi = false → κ ≤ 1) := by
  subst hi
  simp [high]
  exact fun h => h.le

end Transition.Passage
