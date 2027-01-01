module
public import Nonlinear.Density
public import Nonlinear.Focus

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Gate Ehlers

/-! Exact solution, two distinct accumulation values and an
arbitrarily close sequence whose entire tail converges. -/

variable {x : Bianchi32.Data} {ε : ℝ}

def Exact (x : Bianchi32.Data) (ε : ℝ) : Prop :=
  IsOpen (seedStrip x) ∧ (∀ p ∈ seedStrip x,
    SolutionAt (fun z => transfer ε (seedProfile x z)) p) ∧
    ∀ t ξ, seedGroupPoint x t ξ ∈ seedStrip x

theorem exact_solution (x : Bianchi32.Data) (ε : ℝ) : Exact x ε := by
  refine ⟨seedStrip_open x,fun _ hp => seed_transfer_strip x ε hp,fun t ξ => ⟨t,?_⟩⟩
  simp [seedGroupPoint,seedPoint]

def Wsq (x : Bianchi32.Data) (ε t ξ : ℝ) := (reading x ε t ξ 3)^2

/-- Uniform in points on each right half-line. The two sequences of
times do not depend on the solution parameter or on these points. -/
def Recurs (x : Bianchi32.Data) : Prop :=
  ∃ (T S : ℕ → ℝ) (q : State), Repeated.Returns x.val T q ∧
    Tendsto S atTop atTop ∧
    ∀ (ε L : ℝ) (ξ : ℕ → ℝ), (∀ᶠ j in atTop, L ≤ ξ j) →
      Tendsto (fun j => Wsq x ε (T j) (ξ j)) atTop (𝓝 (9/4)) ∧
      Tendsto (fun j => Wsq x ε (S j) (ξ j)) atTop (𝓝 0)

/-- No sparse times in this assertion. The sampling positions can move. -/
def Settles (x : Bianchi32.Data) : Prop :=
  ∀ (ε L : ℝ) (ξ : ℝ → ℝ), (∀ᶠ t in atTop, L ≤ ξ t) →
    Tendsto (fun t => reading x ε t (ξ t)) atTop
      (𝓝 (Repeated.tilt (Repeated.vi Trap.sharp)).U) ∧
    Tendsto (fun t => Wsq x ε t (ξ t)) atTop (𝓝 0)

private theorem sharpW :
    ((Repeated.tilt (Repeated.vi Trap.sharp)).U 3)^2 = 0 := by
  norm_num [Repeated.tilt, Repeated.vi, Transition.Tilt.VI.U,
    Transition.Tilt.VI.num, Trap.sharp]

private theorem returnW {q : State}
    (h : q = Repeated.visitCenter ∨ q = Bianchi51.flip Repeated.visitCenter) :
    0 < 2 - q 1 ∧ q 5 = 0 ∧
      ((Repeated.tilt (Repeated.vi q)).U 3)^2 = 9/4 := by
  rcases h with rfl | rfl <;>
    norm_num [Repeated.tilt,Repeated.vi,Transition.Tilt.VI.U,Transition.Tilt.VI.num,
      Transition.Tilt.VI.delta,Transition.Tilt.VI.rho,Bianchi51.flip,Repeated.visitCenter,
      mul_pow,div_pow,Real.sq_sqrt]

theorem typical_recurs (h : Typical x.val) : Recurs x := by
  obtain ⟨T,q,hr⟩ := h.crossing
  obtain ⟨S,hs,hq⟩ := h.kasner
  obtain ⟨hd,ha,hw⟩ := returnW hr.center
  have hd' : 0 < 2 - Trap.sharp 1 := by
    change 0 < 2 - Real.sqrt 3
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  refine ⟨T,S,q,hr,hs,?_⟩
  intro ε L ξ hξ
  constructor
  · have hh := ((reading_returns x ε hr hr.late hr.approach hd ha hξ).apply_nhds 3).pow 2
    rw [hw] at hh
    exact hh
  · have hh := ((reading_returns x ε hr hs hq hd' rfl hξ).apply_nhds 3).pow 2
    rw [sharpW] at hh
    exact hh

theorem quiet_settles (h : Quiet x.val) : Settles x := by
  intro ε L ξ hξ
  have hu := reading_sharp x ε h tendsto_id hξ
  have hw := (hu.apply_nhds 3).pow 2
  rw [sharpW] at hw
  exact ⟨hu,hw⟩

theorem Recurs.no_limit (h : Recurs x) (ε ξ : ℝ) :
    ¬ ∃ y : ℝ, Tendsto (fun t => Wsq x ε t ξ) atTop (𝓝 y) := by
  rintro ⟨y,hy⟩
  obtain ⟨T,S,q,hr,hs,hh⟩ := h
  obtain ⟨h₁,h₂⟩ := hh ε ξ (fun _ => ξ) (Eventually.of_forall fun _ => le_rfl)
  have he := tendsto_nhds_unique (hy.comp hr.late) h₁
  have he' := tendsto_nhds_unique (hy.comp hs) h₂
  linarith

theorem settling_dense : Dense {y : Bianchi32.Data | Settles y} := by
  exact sharp_dense.mono (fun _ h => quiet_settles h)

/-- Every relative neighborhood of any positive datum contains a
different asymptotic regime from that at the recurrent solutions. -/
theorem unstable_at (h : Typical x.val) (ε : ℝ) :
    Exact x ε ∧ Recurs x ∧
    ∃ y : ℕ → Bianchi32.Data, Tendsto y atTop (𝓝 x) ∧
      ∀ n, y n ≠ x ∧ Exact (y n) ε ∧ Quiet (y n).val ∧ Settles (y n) := by
  obtain ⟨y,hy,hq⟩ := sharp_approximation x
  obtain ⟨T,q,hr⟩ := h.crossing
  refine ⟨exact_solution x ε,typical_recurs h,y,hy,?_⟩
  intro n
  exact ⟨fun he => excludes_return hr (by rw [←he]; exact hq n),
    exact_solution _ ε,hq n,quiet_settles (hq n)⟩

end Nonlinear
