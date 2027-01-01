module
public import Transition.PassageCounter
public import Transition.Lift

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Set Filter
open scoped Matrix Real Topology

/-! Leading rank-one term on physical windows. No relation between
the incoming argument and the rate at which the frequency vanishes
is needed. The test is in the free coefficient chart. -/

variable {m : ℝ} {b : ℝ → Frame} {L κ e : ℕ → ℝ}
  {B : ℕ → ℝ → Base ℝ} {P : ℕ → ℝ → Uniform.Op}

def leadingEntry (m : ℝ) (i j : Fin 4) : ℂ :=
  if i = 2 ∧ j = 3 then ((-(π*m*leading m^2) : ℝ) : ℂ) else 0

private def polynomial (m η : ℝ) (x : Coeff) : Coeff :=
  ![η^2*x 0-η*2*leading m*x 3, η^2*x 1,
    η^2*x 2-η*2*leading m*x 1-π*m*leading m^2*x 3, η^2*x 3]

private theorem polynomial_identity (m : ℝ) {k : ℝ} (hk : 0 < k) (x : Coeff) :
    (k^m)^2 • kasner m k x = polynomial m (k^m) x := by
  have he := (Real.rpow_pos_of_pos hk m).ne'
  funext i
  rw [kasner_apply]
  fin_cases i <;> simp [polynomial] <;> field_simp

private theorem polynomial_zero (m : ℝ) (i j : Fin 4) :
    (polynomial m 0 (basis j) i : ℂ) = leadingEntry m i j := by
  fin_cases i <;> fin_cases j <;> simp [leadingEntry,polynomial,basis]

theorem leading_nonzero (hm : 0 < m) : leadingEntry m 2 3 ≠ 0 := by
  have hc := Normalization.leading_positive hm
  simp [leadingEntry,hm.ne',hc.ne',Real.pi_ne_zero]

theorem leading_limit (hm : 0 < m) (hk : ∀ n, 0 < κ n) (hz : Tendsto κ atTop (𝓝 0))
    (i j : Fin 4) :
    Tendsto (fun n => (κ n^m)^2 • (columns (kasner m (κ n)) i j : ℂ)) atTop
      (𝓝 (leadingEntry m i j)) := by
  have hη : Tendsto (fun n => κ n ^ m) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hm.ne'] using hz.rpow_const (p := m) (Or.inr hm.le)
  have hc : Continuous (fun η => (polynomial m η (basis j) i : ℂ)) := by
    fin_cases i <;> simp only [polynomial] <;> fun_prop
  rw [← polynomial_zero]
  apply (hc.continuousAt.tendsto.comp hη).congr
  intro n
  change (polynomial m (κ n ^ m) (basis j) i : ℂ) = _
  rw [← polynomial_identity _ (hk n), Pi.smul_apply, smul_eq_mul,Complex.ofReal_mul]
  rfl

theorem physical_leading (hm : 0 < m) (he : Tendsto e atTop (𝓝 0))
    (hk : ∀ n, 0 < κ n) (hz : Tendsto κ atTop (𝓝 0))
    (hP : ∀ n, Physical m (κ n) (L n) (e n) b (B n) (P n)) (i j : Fin 4) :
    Tendsto (fun n => (κ n^m)^2 • transfer m (κ n) (L n) b
      (B n (-(L n))) (B n (L n)) (P n (L n)) (basis j) i) atTop (𝓝 (leadingEntry m i j)) := by
  have hd : Tendsto (fun n => (κ n^m)^2 • (transfer m (κ n) (L n) b
      (B n (-(L n))) (B n (L n)) (P n (L n)) (basis j) i -
      (columns (kasner m (κ n)) i j : ℂ))) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ he
    filter_upwards [hz.eventually_le_const zero_lt_one] with n hn
    have H := (hP n).comparison.1 i j
    rw [weight, min_eq_right (Real.rpow_le_one (hk n).le hn hm.le)] at H
    exact H.le
  simpa only [smul_sub,sub_add_cancel,zero_add] using hd.add (leading_limit hm hk hz i j)

/-- In particular, the rank-one limit is achieved with nonzero
twist, both sets of constraints and a single spatial translation.
The family of windows and clocks is chosen before κ. -/
theorem leading_interior (hm : 0 < m) :
    ∃ (b : ℝ → Frame) (L e : ℕ → ℝ) (Q : ℕ → VI)
        (A : ℕ → ℝ → Base ℝ) (R φ : ℕ → ℝ → ℝ),
      Joint.Basis m b ∧ Tendsto L atTop atTop ∧ Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun n => InteriorSeed.budget m (Q n)) atTop (𝓝 0) ∧
      (∀ n, Window m (L n) (e n) b (Q n) (A n) (R n)) ∧
      let D := fun n => Clock.matched (L n) (A n) (R n)
      let C := fun n t => (D n t).toComplex
      (∀ n, Translation (L n) (C n) (φ n)) ∧
      ∀ κ : ℕ → ℝ, (∀ n, 0 < κ n) → Tendsto κ atTop (𝓝 0) →
      ∃ P : ℕ → ℝ → Uniform.Op,
        (∀ n, Physical m (κ n) (L n) (e n) b (D n) (P n)) ∧
        (∀ n (z : Uniform.Space), (C n (-(L n))).Admissible (freq (κ n)) (Uniform.pack.symm z) →
          ∃ v p w, Lifted (L n) (κ n) (C n) (φ n) (fun t => Uniform.pack.symm (P n t z)) v p w) ∧
        ∀ i j, Tendsto (fun n => (κ n^m)^2 • transfer m (κ n) (L n) b
          (D n (-(L n))) (D n (L n)) (P n (L n)) (basis j) i) atTop (𝓝 (leadingEntry m i j)) := by
  obtain ⟨b,L,e,Q,A,R,hb,hL,he,hq,hw,_⟩ := interior_counterexample hm
  choose φ hφ using fun n => (hw n).translation
  refine ⟨b,L,e,Q,A,R,φ,hb,hL,he,hq,hw,hφ,?_⟩
  intro κ hk hz
  choose P hP using fun n => (hw n).waves _ (hk n)
  exact ⟨P,hP,fun n => (hw n).lift (hφ n) (hk n) (hP n),physical_leading hm he hk hz hP⟩

end Transition.Passage
