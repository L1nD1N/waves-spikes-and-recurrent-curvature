module
public import Repeated.RegularTransfer

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiAttractor Bianchi32

/-! # Measured endpoint law for any number of passages -/

def orderedProduct (K : ℝ → ℝ → Mat) (t : ℕ → ℝ) (n : ℕ) : Mat :=
  ((List.range n).reverse.map (fun i => K (t i) (t (i+1)))).prod

private theorem collapse {K : ℝ → ℝ → Mat} {t : ℕ → ℝ}
    (hi : K (t 0) (t 0) = 1)
    (hc : ∀ i, K (t i) (t (i+1)) * K (t 0) (t i) = K (t 0) (t (i+1))) (n : ℕ) :
    orderedProduct K t n = K (t 0) (t n) := by
  induction n with
  | zero => simp [orderedProduct,hi]
  | succ n ih =>
    unfold orderedProduct at *
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, ih, hc]

variable {x : Data} {k : ℝ}

theorem partition_chi (hx : x ∈ positiveData) (hk : k ≠ 0) (t : ℕ → ℝ)
    (hg : ∀ j, Good (orbit x (t j))) (n : ℕ) :
    orderedProduct (transfer x k) t n = transfer x k (t 0) (t n) ∧
    (orderedProduct (transfer x k) t n).det =
      (Real.exp (2*(Sclock x (t n)-Sclock x (t 0))) : ℂ) *
      (boundary (orbit x (t n)) / boundary (orbit x (t 0))) := by
  have hi : transfer x k (t 0) (t 0) = 1 := by
    rw [transfer, measured, travel_self hx hk, mul_one]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (screen_ne hx hk (hg 0)))
  have he := collapse (K := transfer x k) (t := t) hi
    (fun i => transfer_mul hx hk (hg i) _ _) n
  exact ⟨he,by rw [he, transfer_volume hx hk (hg 0) (hg n)]⟩

theorem partition_pair (hx : x ∈ positiveData) (hk : k ≠ 0) (t : ℕ → ℝ)
    (hg : ∀ j, (bg (orbit x (t j))).U 3 ≠ 0) (n : ℕ) :
    orderedProduct (relTransfer x k) t n = relTransfer x k (t 0) (t n) ∧
    (orderedProduct (relTransfer x k) t n).det =
      (Real.exp (2*(Sclock x (t n)-Sclock x (t 0))) : ℂ) *
      (relBoundary (orbit x (t n)) / relBoundary (orbit x (t 0))) := by
  have hi : relTransfer x k (t 0) (t 0) = 1 := by
    rw [relTransfer, relMeasured, travel_self hx hk, mul_one]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (relScreen_ne hx hk (hg 0)))
  have he := collapse (K := relTransfer x k) (t := t) hi
    (fun i => relTransfer_mul hx hk (hg i) _ _) n
  exact ⟨he,by rw [he, relTransfer_volume hx hk (hg 0) (hg n)]⟩

end Repeated
