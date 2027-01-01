module
public import Transition.UniformBound
public import Transition.WallProfile
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Uniform
open Tilt Set

/-! # Uniform transfer for the matched augmented system

All constants are chosen before the frequency. Solutions and normalized
transfer operators are hypotheses. The norm is the Hilbert norm on
(f_X,f_Y,f_Z,f_W,b,p) in the matched coordinate and clock.
-/

def full (A : ℝ → Base ℝ) (R : ℝ → ℝ) (κ : ℝ) : ℝ → Op :=
  fourierGenerator principal (fun s => κ*R s) (fun s => actual (A s) (R s) κ)

def model (U : ℝ → Vec ℝ) (R : ℝ → ℝ) (κ : ℝ) : ℝ → Op :=
  fourierGenerator principal (fun s => κ*R s) (fun s => reference (U s))

/-- Closeness of the forward clock rate suffices, with a factor two. -/
theorem Near.of_rate {A : Base ℝ} {R δ : ℝ} {U : Vec ℝ}
    (hd : δ ≤ 1/2) (hu : ‖A.U-U‖ ≤ δ) (he : |A.e| ≤ δ)
    (hn : |A.N| ≤ δ) (hr : |A.logRate R - 1| ≤ δ) :
    Near A R U (2*δ) := by
  have hδ := (abs_nonneg _).trans he
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h : 1/2 ≤ A.logRate R := by linarith [(abs_le.mp hr).1]
  have hp : 0 < A.logRate R := by linarith
  rw [clock, ← one_div, div_sub_one hp.ne', abs_div, abs_of_pos hp, abs_sub_comm,
    div_le_iff₀ hp]
  exact hr.trans (by nlinarith)

theorem full_apply (A : ℝ → Base ℝ) (R : ℝ → ℝ) (κ s : ℝ) (x : Aug ℂ) :
    full A R κ s (pack x) =
      pack ((A s).toComplex.augMatched (freq κ) (R s) x) :=
  actual_generator (A s) (R s) κ x

theorem model_apply (U : ℝ → Vec ℝ) (R : ℝ → ℝ) (κ s : ℝ) (hR : R s ≠ 0)
    (x : Aug ℂ) :
    let a : Base ℝ := ⟨U s,R s,0,0⟩
    model U R κ s (pack x) = pack (a.toComplex.augMatched (freq κ) (R s) x) := by
  let a : Base ℝ := ⟨U s,R s,0,0⟩
  have H : actual a (R s) κ = reference (U s) := by
    rw [← family_actual, ← family_reference (U s) (sigma a κ)]
    have hc : clock a (R s) = 1 := by simp [clock, Base.logRate, Base.e, a, hR]
    rw [parameters, hc, baseline]
    simp [a, Base.e, Base.toComplex]
  change _ = pack (a.toComplex.augMatched _ _ _)
  rw [←actual_generator, H]
  rfl

/-- The full generator on a mode produced by the real background jet.
Here p is the phase multiplier. -/
theorem full_jet (A : ℝ → Base ℝ) (R : ℝ → ℝ) (κ s : ℝ) (p : ℂ)
    (he : 1-(A s).e^2 ≠ 0) (hc : (A s).c ≠ 0) (hR : R s ≠ 0) (hk : κ ≠ 0)
    (hz : (A s).U 2+(A s).e*((A s).U 0+4) = 0) (hC : (A s).constraint = 0)
    {m : Mode ℂ} (hm : (A s).toComplex.lin (freq κ) m = 0) :
    let B := (A s).toComplex
    let ω := freq κ
    let x := B.augment ω m
    full A R κ s (pack (p • x)) =
      pack ((B.logRate (R s))⁻¹ • (p • (B.augDot ω m (B.rhs ω m) + (ω*B.shiftRate) • x))) := by
  have H := (A s).matched_augmented κ (R s) p he hc (Complex.ofReal_ne_zero.mpr hR) hk hz hC hm
  dsimp only
  rw [full_apply, H.2]

/-- Comparison of normalized transfer matrices with a common clock.
The time-dependent real factor κ R(s) has no size restriction. -/
theorem transfer_bound (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {U : ℝ → Vec ℝ} {R : ℝ → ℝ}
      {κ δ a b : ℝ} {P Q : ℝ → Op},
      κ ≠ 0 → 0 ≤ δ → δ ≤ 1/2 →
      (∀ s ∈ Ico a b, ‖U s‖ ≤ M ∧ Near (A s) (R s) (U s) δ) →
      IsTransfer (full A R κ) P a b → IsTransfer (model U R κ) Q a b →
      ∀ t ∈ Icc a b, ‖P t - Q t‖ ≤ C*δ*(t-a)*Real.exp (C*(t-a)) := by
  obtain ⟨C,hC,h⟩ := lower_bound M
  refine ⟨C,hC,?_⟩
  intro A U R κ δ a b P Q hk hδ hd hU hP hQ t ht
  have H := fun s hs => h (hU s hs).1 (hU s hs).2 hd hk
  exact fourier_transfer_sub_le principal_selfAdjoint (fun s hs => (H s hs).1)
    (fun s hs => (H s hs).2.1) (mul_nonneg hC.le hδ) (fun s hs => (H s hs).2.2)
    hP hQ ht

/-- The same estimate for given solutions without a transfer hypothesis. -/
theorem solution_bound (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {U : ℝ → Vec ℝ} {R : ℝ → ℝ}
      {κ δ a b : ℝ} {u v : ℝ → Space},
      κ ≠ 0 → 0 ≤ δ → δ ≤ 1/2 →
      (∀ s ∈ Ico a b, ‖U s‖ ≤ M ∧ Near (A s) (R s) (U s) δ) →
      SolvesOn (full A R κ) u a b → SolvesOn (model U R κ) v a b → u a = v a →
      ∀ t ∈ Icc a b, ‖u t - v t‖ ≤ C*δ*(t-a)*Real.exp (C*(t-a))*‖v a‖ := by
  obtain ⟨C,hC,h⟩ := lower_bound M
  refine ⟨C,hC,?_⟩
  intro A U R κ δ a b u v hk hδ hd hU hu hv hi t ht
  have H := fun s hs => h (hU s hs).1 (hU s hs).2 hd hk
  exact fourier_solution_sub_le principal_selfAdjoint (fun s hs => (H s hs).1)
    (fun s hs => (H s hs).2.1) (mul_nonneg hC.le hδ) (fun s hs => (H s hs).2.2)
    hu hv hi ht

def taub (m s : ℝ) : Vec ℝ := ![-m*Wall.taubT m s,0,0,m*Wall.taubS m s]

theorem taub_le (m s : ℝ) : ‖taub m s‖ ≤ |m| := by
  have H := Wall.taub_unit m s
  have ht : |Wall.taubT m s| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (Wall.taubS m s)])
  have hs : |Wall.taubS m s| ≤ 1 := abs_le.mpr (by constructor <;> nlinarith [sq_nonneg (Wall.taubT m s)])
  rw [pi_norm_le_iff_of_nonempty]
  intro i
  fin_cases i <;> simp [taub, Real.norm_eq_abs]
  · exact mul_le_of_le_one_right (abs_nonneg _) ht
  · exact mul_le_of_le_one_right (abs_nonneg _) hs

/-- Specialization to the exact Taub shear and exponential matched clock. -/
theorem taub_transfer_bound (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {m κ δ a b : ℝ} {P Q : ℝ → Op},
      |m| ≤ M → κ ≠ 0 → 0 ≤ δ → δ ≤ 1/2 →
      (∀ s ∈ Ico a b, Near (A s) (Real.exp (-s)) (taub m s) δ) →
      IsTransfer (full A (fun s => Real.exp (-s)) κ) P a b →
      IsTransfer (model (taub m) (fun s => Real.exp (-s)) κ) Q a b →
      ∀ t ∈ Icc a b, ‖P t - Q t‖ ≤ C*δ*(t-a)*Real.exp (C*(t-a)) := by
  obtain ⟨C,hC,h⟩ := transfer_bound M
  refine ⟨C,hC,?_⟩
  intro A m κ δ a b P Q hm hk hδ hd hA hP hQ
  exact h hk hδ hd (fun s hs => ⟨(taub_le m s).trans hm,hA s hs⟩) hP hQ

end Transition.Uniform
