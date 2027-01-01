module
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Bianchi32.Comparison
open Metric Set

/-! Composition within a single scale. All maps are in the initial line
chart, after conjugation by the corresponding ideal prefixes. The
hypotheses are needed only on the common ball, not globally. -/
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference of the two chain-rule expressions. The derivatives of
the inverse ideal action at the two output points are U and L. -/
theorem step_error (U V W L A : E →L[ℝ] E)
    (hi : (L.comp A).comp W = ContinuousLinearMap.id ℝ E) :
    ‖(U.comp V).comp W - ContinuousLinearMap.id ℝ E‖ ≤
      (‖U‖*‖V-A‖ + ‖U-L‖*‖A‖) * ‖W‖ := by
  rw [←hi,←ContinuousLinearMap.sub_comp]
  have he : U.comp V - L.comp A = U.comp (V-A) + (U-L).comp A := by
    rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.sub_comp,sub_add_sub_cancel]
  rw [he]
  refine (ContinuousLinearMap.opNorm_comp_le _ W).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add
    (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))

def steps (F : ℕ → E → E) : ℕ → E → E
  | 0 => id
  | n+1 => F n ∘ steps F n

/-- If all conjugated steps are close to the identity, the gain from
normalization is lost linearly in the number of steps. Intermediate
points and derivative estimates are justified in one induction. -/
theorem propagation (F : ℕ → E → E) {K : ℕ} {R e : ℝ} {a x : E}
    (he : 0 ≤ e) (hk : K * e ≤ 1/2) (hr : K * e ≤ R/2)
    (hx : x ∈ ball a (R/2))
    (h : ∀ i < K, ∀ y ∈ ball a R, dist (F i y) y ≤ e ∧
        ∃ L : E →L[ℝ] E, HasFDerivAt (F i) L y ∧
          ‖L-ContinuousLinearMap.id ℝ E‖ ≤ e) (n : ℕ) (hn : n ≤ K) :
    dist (steps F n x) x ≤ n * e ∧ steps F n x ∈ ball a R ∧
      ∃ V : E →L[ℝ] E, HasFDerivAt (steps F n) V x ∧
        ‖V-ContinuousLinearMap.id ℝ E‖ ≤ 2*(n*e) := by
  have hc : ∀ j ≤ K, ∀ y : E, dist y x ≤ j*e → y ∈ ball a R := by
    intro j hj y hy
    have hu := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ K by exact_mod_cast hj) he
    rw [mem_ball] at hx ⊢
    linarith only [hu,hr,hx,hy,dist_triangle y x a]
  induction n with
  | zero =>
    have hz : dist (steps F 0 x) x ≤ (0:ℕ)*e := by simp [steps]
    exact ⟨hz,hc 0 hn _ hz,_,hasFDerivAt_id x,by simp⟩
  | succ j ih =>
    have hj := Nat.le_of_succ_le hn
    obtain ⟨hy,hb,V,hV,hv⟩ := ih hj
    obtain ⟨hf,U,hU,hu⟩ := h j hn _ hb
    have hz : dist (steps F (j+1) x) x ≤ ((j+1:ℕ):ℝ)*e := by
      have ht := dist_triangle (F j (steps F j x)) (steps F j x) x
      simp only [steps,Function.comp_apply,Nat.cast_add,Nat.cast_one]
      linarith only [hf,hy,ht]
    refine ⟨hz,hc _ hn _ hz, U.comp V,hU.comp x hV,?_⟩
    have hv2 : ‖V‖ ≤ 2 := by
      have hj' := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ K by exact_mod_cast hj) he
      have hI : ‖ContinuousLinearMap.id ℝ E‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      linarith only [hv,hI,hj',hk,norm_le_norm_sub_add V (ContinuousLinearMap.id ℝ E)]
    have hw : ‖U.comp V - V‖ ≤ e*2 := by
      have ht := ContinuousLinearMap.opNorm_comp_le (U-ContinuousLinearMap.id ℝ E) V
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp] at ht
      exact ht.trans (mul_le_mul hu hv2 (norm_nonneg _) he)
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hw,hv,norm_sub_le_norm_sub_add_norm_sub (U.comp V) V
      (ContinuousLinearMap.id ℝ E)]

end Bianchi32.Comparison
