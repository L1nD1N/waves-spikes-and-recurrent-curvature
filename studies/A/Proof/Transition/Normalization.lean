module
public import Transition.RadiationBase
public import Transition.Shear

@[expose] public section
noncomputable section
namespace Transition.Normalization
open Wall Shear Filter Real Asymptotics
open scoped Topology

/-! Normalize scalar solutions by their tail coefficients and Wronskians.
This avoids assuming a named special-function library. The second column
can still be translated by a multiple of the first column. -/

abbrev Condition := (ℝ → Jet) → ℝ → Prop

def combine (f g : ℝ → Jet) (p q : ℝ) (t : ℝ) := Pair.eval ⟨f t,g t⟩ p q

def LinearTail (P : Condition) : Prop :=
  ∀ {f g : ℝ → Jet} {a b : ℝ}, P f a → P g b →
    ∀ p q : ℝ, P (combine f g p q) (p*a+q*b)

theorem long_linear : LinearTail Long := by
  intro f g a b hf hg p q
  constructor
  · have hs : ∀ {v : ℝ → ℝ}, Slow v → ∀ r : ℝ, Slow (fun t => r*v t) := by
      intro v hv r
      unfold Slow bounded at *
      simpa only [mul_div_assoc] using hv.const_mul_left r
    exact (hs hf.val p).add (hs hg.val q)
  · exact (hf.rate.const_mul p).add (hg.rate.const_mul q)

theorem trans_linear (m : ℝ) : LinearTail (Trans m) := by
  intro f g a b hf hg p q
  constructor
  · refine ((hf.val.const_mul p).add (hg.val.const_mul q)).congr ?_
    intro t
    simp [X, combine, Pair.eval]
    ring
  · have h := (hf.rate.const_mul p).add (hg.rate.const_mul q)
    rw [mul_zero,mul_zero,add_zero] at h
    refine h.congr ?_
    intro t
    simp [Xdot,combine,Pair.eval]
    ring

theorem normalized_pair {P : Condition} (hP : LinearTail P)
    {A : ℝ → ℝ} {a b d t₀ : ℝ} (ha : a ≠ 0) (hd : d ≠ 0)
    {f g : ℝ → Jet} (hf : ∀ t, JetAt (A t) f t) (hg : ∀ t, JetAt (A t) g t)
    (hw : bracket (g t₀) (f t₀) = 1) (hfa : P f a) (hgb : P g b) :
    ∃ j y : ℝ → Jet,
      (∀ t, JetAt (A t) j t) ∧ (∀ t, JetAt (A t) y t) ∧
      (∀ t, bracket (j t) (y t) = wr) ∧ P j 0 ∧ P y d := by
  let c := wr/d
  refine ⟨combine f g (-b*c) (a*c), combine f g (d/a) 0,
    fun t => (hf t).combine (hg t) _ _, fun t => (hf t).combine (hg t) _ _, ?_, ?_, ?_⟩
  · intro t
    have H := (Radiation.bracket_const hg hf t t₀).trans hw
    simp only [bracket,combine,Pair.eval,c] at H ⊢
    field_simp
    linear_combination wr*a*d * H
  · have H := hP hfa hgb (-b*c) (a*c)
    rwa [show -b*c*a+a*c*b=0 by ring] at H
  · have H := hP hfa hgb (d/a) 0
    simpa [ha] using H

theorem leading_positive {m : ℝ} (hm : 0 < m) : 0 < leading m := by
  unfold leading
  exact div_pos (mul_pos (rpow_pos_of_pos (by norm_num) _) (Gamma_pos_of_pos hm)) pi_pos

end Transition.Normalization
