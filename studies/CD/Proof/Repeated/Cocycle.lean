module

public import Repeated.Propagator
public import Repeated.Base
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section

namespace Repeated

open scoped Matrix.Norms.Elementwise

open Classical in
/-- Evolution from time s to time t. The fallback value is unused for continuous A. -/
def fund (A : ℝ → Mat) (s : ℝ) : ℝ → Mat :=
  if ha : Continuous A then (fundamental A ha s).choose else fun _ => 1

theorem fund_self (A : ℝ → Mat) (ha : Continuous A) (s : ℝ) :
    fund A s s = 1 := by
  rw [fund, dite_eq_left ha]
  exact (fundamental A ha s).choose_spec.1

theorem fund_deriv (A : ℝ → Mat) (ha : Continuous A) (s t : ℝ) :
    HasDerivAt (fund A s) (A t * fund A s t) t := by
  rw [fund, dite_eq_left ha]
  exact (fundamental A ha s).choose_spec.2 t

/-- Composition holds in either time direction. -/
theorem fund_mul (A : ℝ → Mat) (ha : Continuous A) (s u t : ℝ) :
    fund A u t * fund A s u = fund A s t := by
  have h : (fun r => fund A u r * fund A s u) = fund A s := by
    refine fundamental_unique ha (s := u) ?_ ?_ (fund_deriv A ha s)
    · rw [fund_self A ha, one_mul]
    · intro r
      rw [← mul_assoc]
      open scoped Matrix.Norms.Operator in
        exact (fund_deriv A ha u r).mul_const (fund A s u)
  exact congrFun h t

/-- The factor indexed by zero acts first, so it is rightmost in the product.
The cut times may repeat or change order. -/
theorem fund_prod (A : ℝ → Mat) (ha : Continuous A) (t : ℕ → ℝ) (n : ℕ) :
    ((List.range n).reverse.map (fun i => fund A (t i) (t (i+1)))).prod =
      fund A (t 0) (t n) := by
  induction n with
  | zero => simp [fund_self A ha]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, fund_mul A ha]

end Repeated

