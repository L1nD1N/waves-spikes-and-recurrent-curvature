module
public import Bianchi51.Main

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi51

/-! A fixed quadratic forward endpoint and a nonquadratic backward endpoint
cannot meet a pair of distinct walls in any integral chamber. -/

/-- The norm form X² + 4XY + Y² has discriminant 12. Its pullback by
a nonsingular matrix is still nonzero over the integers. -/
private theorem independent {q : ℝ} (hq : Nonquad q) {g : Basis2} (hg : g.Valid)
    (a b c d : ℤ) (hn : a*d - b*c ≠ 0) :
    (a*g.num q + b*g.den q) * (2+Real.sqrt 3) + (c*g.num q + d*g.den q) ≠ 0 := by
  intro he
  let X := a*g.num q + b*g.den q
  let Y := c*g.num q + d*g.den q
  have H : X^2 + 4*X*Y + Y^2 = 0 := by
    have hu : Y = -X*(2+Real.sqrt 3) := by
      change X*(2+Real.sqrt 3) + Y = 0 at he
      linear_combination he
    rw [hu]
    linear_combination X^2 * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))
  let A := a^2+4*a*c+c^2
  let B := 2*a*b+4*(a*d+b*c)+2*c*d
  let C := b^2+4*b*d+d^2
  have h := hq.transform hg A B C (by
    unfold A B C
    push_cast
    unfold X Y at H
    linear_combination H)
  have disc : 12*(a*d-b*c)^2 = B^2 - 4*A*C := by unfold A B C; ring
  rw [h.1, h.2.1, h.2.2] at disc
  exact (mul_ne_zero (by norm_num : (12 : ℤ) ≠ 0) (pow_ne_zero 2 hn)) (by simpa using disc)

private theorem bilinear {q : ℝ} (hq : Nonquad q) {g : Basis2} (hg : g.Valid)
    (a b c d : ℤ) (hn : a*d - b*c ≠ 0) :
    (a*g.num q + b*g.den q)*g.num (2+Real.sqrt 3) +
    (c*g.num q + d*g.den q)*g.den (2+Real.sqrt 3) ≠ 0 := by
  intro h
  have hdet : g.a*g.d-g.b*g.c ≠ 0 := by
    intro he
    unfold Valid at hg
    rw [he] at hg
    norm_num at hg
  apply independent hq hg (a*g.a+c*g.c) (b*g.a+d*g.c) (a*g.b+c*g.d) (b*g.b+d*g.d)
  · convert mul_ne_zero hn hdet using 1
    ring
  · push_cast
    unfold num den at *
    linear_combination h

private theorem separate {n d u v t : ℝ} (hn : n ≠ 0) (hd : d ≠ 0)
    (h₀ : n*v-d*u ≠ 0)
    (h₁ : (2*n+d)*u + (n+2*d)*v ≠ 0)
    (h₂ : n*u+d*v ≠ 0)
    (i j : Wall) (hne : i ≠ j)
    (hi : coord i (spin n d) + t*coord i (spin u v) = 0)
    (hj : coord j (spin n d) + t*coord j (spin u v) = 0) : False := by
  have hm : coord i (spin n d)*coord j (spin u v) -
      coord j (spin n d)*coord i (spin u v) = 0 := by
    linear_combination coord j (spin u v)*hi - coord i (spin u v)*hj
  have h₃ (hc : -2*n*d + t*(-2*u*v) = 0) :
      (d^2+2*n*d)*(-2*u*v) - (-2*n*d)*(v^2+2*u*v) ≠ 0 := by
    have hv : v ≠ 0 := by
      intro he
      rw [he] at hc
      exact mul_ne_zero hn hd (by linear_combination -hc/2)
    intro he
    apply mul_ne_zero (mul_ne_zero h₀ hd) hv
    linear_combination he/2
  cases i <;> cases j <;> try exact hne rfl
  all_goals simp only [coord, spin] at hm
  · apply mul_ne_zero h₀ h₁
    linear_combination hm
  · apply mul_ne_zero h₀ h₂
    linear_combination -hm/2
  · apply mul_ne_zero h₀ h₁
    linear_combination -hm
  · exact h₃ hj hm
  · apply mul_ne_zero h₀ h₂
    linear_combination hm/2
  · exact h₃ hi (by linear_combination -hm)

theorem no_ties {q : ℝ} (hq : Nonquad q) (g : Basis2) (hg : g.Valid)
    (i j : Wall) (hne : i ≠ j) (t : ℝ)
    (hi : coord i (g.leg q (2+Real.sqrt 3) t) = 0) :
    coord j (g.leg q (2+Real.sqrt 3) t) ≠ 0 := by
  intro hj
  rw [leg_coord] at hi hj
  have hn : g.num q ≠ 0 := by
    intro he
    exact one_ne_zero (hq.transform hg 1 0 0 (by simp [he])).1
  apply separate hn (hq.den hg) _ _ _ i j hne hi hj
  · intro he
    apply bilinear hq hg 0 (-1) 1 0 (by norm_num)
    push_cast
    linear_combination he
  · simpa using bilinear hq hg 2 1 1 2 (by norm_num)
  · simpa using bilinear hq hg 1 0 0 1 (by norm_num)

end Nonlinear.Gate
