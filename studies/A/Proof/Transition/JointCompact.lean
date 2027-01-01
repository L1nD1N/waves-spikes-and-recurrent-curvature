module
public import Transition.JointBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter Set
open scoped Matrix Real Topology

/-! Compactness in the wavelength parameter and inversion of the
endpoint maps. No continuity at frequency zero is assumed. -/

variable {l : Ultrafilter ℕ} {u : ℕ → ℝ} {a b : ℝ}

theorem bounded_limit (h : ∀ᶠ i in (l : Filter ℕ), u i ∈ Icc a b) :
    ∃ x ∈ Icc a b, Tendsto u (l : Filter ℕ) (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (l.map u) (Ultrafilter.mem_map.mpr h)
  rw [Ultrafilter.coe_map] at ht
  exact ⟨x,hx,ht⟩

theorem positive_cases (h : ∀ᶠ i in (l : Filter ℕ), 0 < u i) :
    Tendsto u (l : Filter ℕ) atTop ∨ Tendsto u (l : Filter ℕ) (𝓝[>] 0) ∨
    ∃ x : ℝ, 0 < x ∧ Tendsto u (l : Filter ℕ) (𝓝 x) := by
  by_cases hu : Tendsto u (l : Filter ℕ) atTop
  · exact Or.inl hu
  rw [tendsto_atTop] at hu
  push Not at hu
  obtain ⟨B,hB⟩ := hu
  have hh : ∀ᶠ i in (l : Filter ℕ), u i < B :=
    hB
  obtain ⟨x,hx,ht⟩ := bounded_limit (u := u) (a := 0) (b := B)
    ((h.and hh).mono (fun _ H => ⟨H.1.le, H.2.le⟩))
  rcases hx.1.eq_or_lt with h₀|hp
  · rw [← h₀] at ht
    exact .inr (.inl (tendsto_nhdsWithin_iff.mpr ⟨ht,h⟩))
  exact .inr (.inr ⟨x,hp,ht⟩)

/-- A violating sequence would remain violating along every refining
ultrafilter. The frequency and the two cuts may vary together. -/
theorem uniform_of_sequences (S P : ℝ → ℝ → Prop)
    (h : ∀ (f : Ultrafilter ℕ) (L κ : ℕ → ℝ),
      Tendsto L (f : Filter ℕ) atTop → (∀ᶠ i in (f : Filter ℕ), S (κ i) (L i)) →
      ∀ᶠ i in (f : Filter ℕ), P (κ i) (L i)) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ κ, S κ L → P κ L := by
  by_contra hn
  push Not at hn
  choose L hL κ hs hp using fun n : ℕ => hn (n : ℝ)
  let f := Ultrafilter.of (atTop : Filter ℕ)
  have ht : Tendsto L (f : Filter ℕ) atTop :=
    (tendsto_atTop_mono hL tendsto_natCast_atTop_atTop).mono_left (Ultrafilter.of_le _)
  obtain ⟨i,hi⟩ := (h f L κ ht (Eventually.of_forall hs)).exists
  exact hp i hi

lemma inverse_limit {f : Filter ℕ} {A : ℕ → Mat} {M : Mat}
    (hu : IsUnit M) (h : Tendsto A f (𝓝 M)) :
    Tendsto (fun n => (A n)⁻¹) f (𝓝 M⁻¹) := by
  have H : ContinuousAt Inv.inv M := by
    refine continuousAt_matrix_inv M ?_
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det M).mp hu).ne_zero
  exact H.tendsto.comp h

lemma jump_entry (m a x y k : ℝ) :
    (outAt m a * (columns (jump x y k))⁻¹) 2 3 = outAt m a 2 3 := by
  rw [jump_inverse]
  simp [Matrix.mul_apply, Fin.sum_univ_four, columns, jump, undo, basis]

lemma jumpAt_entry (m : ℝ) (b : ℝ → Frame) (x : ℝ) :
    law m b x 2 3 = outAt m 1 2 3 := jump_entry _ _ _ _ _

end Transition.Joint
