module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Set

/-! For fixed nonquadratic backward data, at most three forward
directions per integral basis need be discarded to avoid ties.
Eliminating the common time gives the determinant of two wall
coordinates. Its factorization in homogeneous coordinates leaves
one projective coincidence and at most one linear condition per pair. -/

namespace Ties

variable {q p : ℝ} {g : Basis2}

private lemma orthogonal (g : Basis2) (q A B : ℝ)
    (h : A*g.num q + B*g.den q ≠ 0) :
    {x : ℝ | A*g.num x + B*g.den x = 0}.Countable := by
  apply Set.Subsingleton.countable
  intro x hx y hy
  change A*g.num x + B*g.den x = 0 at hx
  change A*g.num y + B*g.den y = 0 at hy
  apply mul_left_cancel₀ h
  unfold num den at *
  linear_combination (q-y)*hx - (q-x)*hy

private lemma independent (hg : g.Valid) (hn : p ≠ q) :
    g.num q*g.den p - g.den q*g.num p ≠ 0 := by
  have hd : ((g.a:ℝ)*g.d - g.b*g.c)^2 = 1 := by exact_mod_cast hg
  have h : (g.a:ℝ)*g.d - g.b*g.c ≠ 0 := by
    intro he
    rw [he] at hd
    norm_num at hd
  rw [show g.num q*g.den p - g.den q*g.num p =
      ((g.a:ℝ)*g.d - g.b*g.c)*(q-p) by unfold num den; ring]
  exact mul_ne_zero h (sub_ne_zero.mpr hn.symm)

private lemma factors {n d u v : ℝ} {i j : Wall} (hne : i ≠ j)
    (hn : n*v-d*u ≠ 0) (hd : d ≠ 0) (hv : v ≠ 0)
    (he : coord i (spin n d)*coord j (spin u v) -
          coord j (spin n d)*coord i (spin u v) = 0) :
    (2*n+d)*u + (n+2*d)*v = 0 ∨ n*u+d*v = 0 := by
  have h₁ (h : (n^2-d^2)*(v^2+2*u*v) - (d^2+2*n*d)*(u^2-v^2) = 0) :
      (2*n+d)*u + (n+2*d)*v = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination h
  have h₂ (h : (n^2-d^2)*(-2*u*v) - (-2*n*d)*(u^2-v^2) = 0) :
      n*u+d*v = 0 := by
    apply mul_left_cancel₀ hn
    linear_combination -h/2
  have h₃ (h : (d^2+2*n*d)*(-2*u*v) - (-2*n*d)*(v^2+2*u*v) = 0) : False := by
    apply (mul_ne_zero (mul_ne_zero hn hd) hv)
    linear_combination h/2
  cases i <;> cases j <;> try exact (hne rfl).elim
  all_goals simp only [coord,spin] at he
  · exact Or.inl (h₁ he)
  · exact Or.inr (h₂ he)
  · exact Or.inl (h₁ (by linear_combination -he))
  · exact (h₃ he).elim
  · exact Or.inr (h₂ (by linear_combination -he))
  · exact (h₃ (by linear_combination -he)).elim

def collisions (q : ℝ) (g : Basis2) : Set ℝ :=
  {p | Nonquad p ∧ g.Valid ∧ ∃ i j : Wall, i ≠ j ∧ ∃ t,
    coord i (g.leg q p t) = 0 ∧ coord j (g.leg q p t) = 0}

theorem countable_collisions (hq : Nonquad q) (g : Basis2) :
    (collisions q g).Countable := by
  by_cases hg : g.Valid
  · have hd := hq.den hg
    have h₁ := orthogonal g q (2*g.num q+g.den q) (g.num q+2*g.den q)
      (by nlinarith [sq_pos_of_ne_zero hd,sq_nonneg (g.num q + g.den q)])
    have h₂ := orthogonal g q (g.num q) (g.den q)
      (by nlinarith [sq_pos_of_ne_zero hd])
    apply ((h₁.union h₂).insert q).mono
    rintro p ⟨hp,_,i,j,hij,t,hi,hj⟩
    by_cases hn : p = q
    · exact Or.inl hn
    right
    rw [leg_coord] at hi hj
    apply factors hij (independent hg hn) hd (hp.den hg)
    change coord i (g.pt q)*coord j (g.pt p) - coord j (g.pt q)*coord i (g.pt p) = 0
    linear_combination coord j (g.pt p)*hi - coord i (g.pt p)*hj
  · exact countable_empty.mono (fun _ hx => (hg hx.2.1).elim)

end Ties

/-- All nongeneric forward directions at a nonquadratic backward endpoint
are contained in a countable union of finite collision sets and the
quadratic exceptions. -/
theorem generic_countable {q : ℝ} (hq : Nonquad q) :
    {p : ℝ | ¬ Generic q p}.Countable := by
  have hc := countable_iUnion (fun a : ℤ => countable_iUnion (fun b : ℤ =>
    countable_iUnion (fun c : ℤ => countable_iUnion (fun d : ℤ =>
      Ties.countable_collisions hq ⟨a,b,c,d⟩))))
  apply (bad_countable.union hc).mono
  intro p hp
  by_cases hn : Nonquad p
  · right
    change ¬ Generic q p at hp
    unfold Generic at hp
    have hh := (not_and.mp hp) hn
    push Not at hh
    obtain ⟨⟨a,b,c,d⟩,hg,i,j,hij,t,hi,hj⟩ := hh
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨c,mem_iUnion.mpr
      ⟨d,hn,hg,i,j,hij,t,hi,hj⟩⟩⟩⟩
  · exact Or.inl hn

end Bianchi51
