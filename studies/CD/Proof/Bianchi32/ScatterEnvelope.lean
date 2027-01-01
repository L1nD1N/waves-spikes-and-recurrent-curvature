module
public import Bianchi32.ScatterHyper

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open Set Filter

/-! A moving comparison primitive bounds the integrated separation of
two translated tanh profiles. A direct supremum estimate would lose an
extra factor of the passage length. No assumption on which phase is
larger is used, and the translations need not be small. -/

def spread (A x : ℝ) := primitive (x+A) - primitive (x-A)
def widthRate (A x : ℝ) := Real.tanh (x+A)-Real.tanh (x-A)

variable {A M B K P : ℝ}

theorem spread_bound (ha : 0 ≤ A) (x : ℝ) : |spread A x| ≤ 2*A := by
  refine (primitive_lip _ _).trans ?_
  rw [show x+A-(x-A) = 2*A by ring,abs_of_nonneg (by positivity)]

theorem width_bound {x y : ℝ} (h : |x-y| ≤ A) :
    |Real.tanh x - Real.tanh y| ≤ widthRate A x := by
  have ha := (abs_nonneg _).trans h
  have hb := abs_le.mp h
  have h1 := tanh_mono (show x-A ≤ y by linarith)
  have h2 := tanh_mono (show y ≤ x+A by linarith)
  have h3 := tanh_mono (show x-A ≤ x by linarith)
  have h4 := tanh_mono (show x ≤ x+A by linarith)
  rw [abs_le,widthRate]
  constructor <;> linarith only [h1,h2,h3,h4]

theorem spread_deriv (A x : ℝ) : HasDerivAt (spread A) (widthRate A x) x := by
  convert! ((primitive_deriv (x+A)).comp x ((hasDerivAt_id' x).add_const A)).sub
    ((primitive_deriv (x-A)).comp x ((hasDerivAt_id' x).sub_const A)) using 1
  simp [widthRate]

theorem monotone_endpoint {x x' : ℝ → ℝ} (hm : 0 ≤ M)
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (x' t) t)
    (hl : ∀ t ∈ Icc 0 M, 0 ≤ x' t) : x 0 ≤ x M := by
  have h := monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (HasDerivAt.continuousOn hx)
    (fun s hs => (hx s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [(hx s (interior_subset hs)).deriv]
      exact hl s (interior_subset hs))
  exact h (left_mem_Icc.mpr hm) (right_mem_Icc.mpr hm) hm

theorem profile_estimate {x x' y y' z : ℝ → ℝ}
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hx : ∀ t ∈ Icc 0 M, HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Icc 0 M, HasDerivAt y (y' t) t)
    (hl : ∀ t ∈ Icc 0 M, 1 ≤ B*y' t)
    (hp : ∀ t ∈ Icc 0 M, |y t-z t| ≤ A)
    (h : ∀ t ∈ Icc 0 M, |x' t| ≤ K*(P+|Real.tanh (y t)-Real.tanh (z t)|)) :
    |x M-x 0| ≤ K*(P*M+4*B*A) := by
  let g := fun t => K*(P*t+B*spread A (y t))
  let g' := fun t => K*(P+B*(widthRate A (y t)*y' t))
  have hg (s : ℝ) (hs : s ∈ Icc 0 M) : HasDerivAt g (g' s) s := by
    convert! (((hasDerivAt_id' s).const_mul P).add
      (((spread_deriv A (y s)).comp s (hy s hs)).const_mul B)).const_mul K using 1
    simp [g']
  have hh (s : ℝ) (hs : s ∈ Icc 0 M) : |x' s| ≤ g' s := by
    have hr := width_bound (hp s hs)
    have h1 := mul_le_mul_of_nonneg_left (hl s hs) ((abs_nonneg _).trans hr)
    exact (h s hs).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (by linarith only [hr,h1]) _) hk)
  have h1 := monotone_endpoint hm (fun s hs => (hg s hs).sub (hx s hs))
    (fun s hs => sub_nonneg.mpr (abs_le.mp (hh s hs)).2)
  have h2 := monotone_endpoint hm (fun s hs => (hg s hs).add (hx s hs))
    (fun s hs => by linarith only [(abs_le.mp (hh s hs)).1])
  have he : |x M - x 0| ≤ g M-g 0 := by
    simp only [Pi.sub_apply,Pi.add_apply] at h1 h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2]
  refine he.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (spread_bound ha (y M))).2 (mul_nonneg hk hb)
  have h4 := mul_le_mul_of_nonneg_left (abs_le.mp (spread_bound ha (y 0))).1 (mul_nonneg hk hb)
  unfold g
  linarith only [h3,h4]

end Bianchi32.Scatter
