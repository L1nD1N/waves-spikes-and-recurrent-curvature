module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport

namespace Root

/-! A wall pulls back to an integral linear form A m + B u + C v.
On the spin parametrization its binary discriminant divided by four
is one. This forces the three coefficients to have a common sign. -/

variable {g h : Basis2} {i : Wall} {Y : W}

def left (g : Basis2) : Wall → ℤ
  | .frame1 => g.a^2 - g.c^2
  | .frame3 => g.c^2 + 2*g.a*g.c
  | .curvature => -2*g.a*g.c

def mixed (g : Basis2) : Wall → ℤ
  | .frame1 => g.a*g.b - g.c*g.d
  | .frame3 => g.c*g.d + g.a*g.d + g.b*g.c
  | .curvature => -(g.a*g.d + g.b*g.c)

def right (g : Basis2) (i : Wall) := g.tip i - mixed g i

def form (g : Basis2) (i : Wall) (Y : W) : ℝ :=
  (left g i : ℝ)*Y.m + (g.tip i : ℝ)*Y.u + (right g i : ℝ)*Y.v

theorem form_spin (g : Basis2) (i : Wall) (x y : ℝ) :
    form g i (spin x y) =
      coord i (spin (g.a*x+g.b*y) (g.c*x+g.d*y)) := by
  cases i <;> simp only [form,left,right,mixed,tip,row1,row2,dot,coord,spin] <;>
    push_cast <;> ring

theorem discr (hg : g.Valid) (i : Wall) :
    (left g i)^2 - left g i * g.tip i + (g.tip i - right g i)^2 = 1 := by
  unfold Valid at hg
  cases i <;> simp only [left,right,mixed,tip,row1,row2,dot] <;> linear_combination hg

private theorem middle_pos {A B C : ℤ} (he : A^2 - A*B + (B-C)^2 = 1)
    (hb : 0 < B) : 0 ≤ A ∧ 0 ≤ C := by
  have hb' : 1 ≤ B := by omega
  constructor
  · by_contra! h
    have h' : A ≤ -1 := by omega
    nlinarith only [he,hb',h',sq_nonneg (B-C),sq_nonneg (A+1),
      mul_nonneg (show 0 ≤ -1-A by omega) hb.le]
  · by_contra! h
    have hh : B+1 ≤ B-C := by omega
    nlinarith only [he,hb',sq_nonneg (2*A-B),sq_nonneg B,
      mul_self_le_mul_self (show 0 ≤ B+1 by omega) hh]

theorem coherent {A B C : ℤ} (he : A^2 - A*B + (B-C)^2 = 1) :
    (0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C) ∨ (A ≤ 0 ∧ B ≤ 0 ∧ C ≤ 0) := by
  rcases lt_trichotomy 0 B with hb|hb|hb
  · obtain ⟨ha,hc⟩ := middle_pos he hb
    exact Or.inl ⟨ha,hb.le,hc⟩
  · subst B
    have h : A = 0 ∨ C = 0 := by
      by_contra! hh
      have ha : 1 ≤ A^2 := by have := sq_pos_of_ne_zero hh.1; omega
      have hc : 1 ≤ C^2 := by have := sq_pos_of_ne_zero hh.2; omega
      linarith
    omega
  · have hh : (-A)^2 - (-A)*(-B) + (-B- -C)^2 = 1 := by linear_combination he
    obtain ⟨ha,hc⟩ := middle_pos hh (neg_pos.mpr hb)
    exact Or.inr ⟨neg_nonneg.mp ha,hb.le,neg_nonneg.mp hc⟩

private theorem strict {A B C : ℤ} (he : A^2 - A*B + (B-C)^2 = 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hy : Inside Y) :
    0 < (A:ℝ)*Y.m + (B:ℝ)*Y.u + (C:ℝ)*Y.v := by
  have hm : 0 < Y.m := hy .frame1
  have hu : 0 < Y.u := hy .frame3
  have hv : 0 < Y.v := hy .curvature
  rcases ha.eq_or_lt with ha|ha
  · rcases hb.eq_or_lt with hb|hb
    · rcases hc.eq_or_lt with hc|hc
      · subst A B C; norm_num at he
      · positivity
    · positivity
  · positivity

theorem signs (hg : g.Valid) (i : Wall) (hy : Inside Y) :
    (0 ≤ left g i ∧ 0 ≤ g.tip i ∧ 0 ≤ right g i ∧ 0 < form g i Y) ∨
    (left g i ≤ 0 ∧ g.tip i ≤ 0 ∧ right g i ≤ 0 ∧ form g i Y < 0) := by
  have h := discr hg i
  rcases coherent h with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · exact Or.inl ⟨ha,hb,hc,strict h ha hb hc hy⟩
  · have hh : (-(left g i))^2 - (-left g i)*(-g.tip i) +
        (-g.tip i - -right g i)^2 = 1 := by linear_combination h
    have hp := strict hh (neg_nonneg.mpr ha) (neg_nonneg.mpr hb) (neg_nonneg.mpr hc) hy
    refine Or.inr ⟨ha,hb,hc,?_⟩
    push_cast at hp
    unfold form
    linarith only [hp]

/-- The projective inverse is exact on spin vectors because the
determinant is squared. In particular no denominator test is needed. -/
theorem transfer_pt (hh : h.Valid) (g : Basis2) (i : Wall) (x : ℝ) :
    form (g.comp h.adj) i (h.pt x) = coord i (g.pt x) := by
  let D := (h.a:ℝ)*h.d - h.b*h.c
  have hd : D^2 = 1 := by unfold D; exact_mod_cast hh
  have hn : (g.comp h.adj).a * h.num x + (g.comp h.adj).b * h.den x = D * g.num x := by
    simp only [comp,adj,num,den,D]
    push_cast
    ring
  have hm : (g.comp h.adj).c * h.num x + (g.comp h.adj).d * h.den x = D * g.den x := by
    simp only [comp,adj,num,den,D]
    push_cast
    ring
  have he (u v : ℝ) : spin (D*u) (D*v) = spin u v := by
    simp only [spin,W.mk.injEq,mul_pow,hd,one_mul,true_and]
    constructor
    · linear_combination (2*u*v)*hd
    · linear_combination -(2*u*v)*hd
  rw [pt,form_spin,hn,hm,he,pt]

theorem transfer_leg (hh : h.Valid) (g : Basis2) (i : Wall) (q p s : ℝ) :
    form (g.comp h.adj) i (h.leg q p s) = coord i (g.leg q p s) := by
  rw [leg_coord,←transfer_pt hh,←transfer_pt hh]
  simp only [form,leg,joint]
  ring

theorem mirror_comp (g h : Basis2) (i : Wall) :
    (g.mirror i).comp h = (g.comp h).mirror i := by
  cases i <;> simp only [mirror,comp,Basis2.mk.injEq] <;> ring_nf <;> simp

/-- At the integral test point (1,1,1), a row (a,b) has squared
length 3a² + 2b² - ab in the corresponding positive definite form. -/
def normSq (a b : ℤ) := 3*a^2 + 2*b^2 - a*b

theorem normSq_nonneg (a b : ℤ) : 0 ≤ normSq a b := by
  unfold normSq
  nlinarith [sq_nonneg (a-b)]

/-- Evaluation of 4m + 10u + 9v on the image of the test point. -/
def mass (g : Basis2) : ℤ :=
  3 * normSq g.a g.b + 5 * normSq g.c g.d + normSq (g.a+g.c) (g.b+g.d)

theorem mass_nonneg (g : Basis2) : 0 ≤ mass g := by
  unfold mass
  linarith only [normSq_nonneg g.a g.b,normSq_nonneg g.c g.d,
    normSq_nonneg (g.a+g.c) (g.b+g.d)]

theorem mass_mirror (g : Basis2) (i : Wall) :
    mass (g.mirror i) = mass g + 2 * (left g i + g.tip i + right g i) := by
  cases i <;> simp only [mass,normSq,mirror,left,right,mixed,tip,row1,row2,dot] <;> ring

theorem decrease (hg : g.Valid) (hy : Inside Y) (hi : form g i Y < 0) :
    (mass (g.mirror i)).toNat < (mass g).toNat := by
  obtain ⟨ha,hb,hc,_⟩ := (signs hg i hy).resolve_left (fun h => hi.not_ge h.2.2.2.le)
  have he : left g i + g.tip i + right g i < 0 := by
    by_contra! h
    have hh := discr hg i
    rw [show left g i = 0 by omega,show g.tip i = 0 by omega,
      show right g i = 0 by omega] at hh
    norm_num at hh
  have := mass_mirror g i
  have := mass_nonneg (g.mirror i)
  omega

/-- The nonnegative chamber determines the integral map up to the
central sign. The tip first reduces the two rows to an orthonormal pair.
The two faces meeting that tip then select the correct sector. -/
theorem terminal_pt (hg : g.Valid) (hy : Inside Y) (hn : ∀ i, 0 ≤ form g i Y) :
    ∀ x, g.pt x = spin x 1 := by
  have hh (i : Wall) := (signs hg i hy).resolve_right (fun h => h.2.2.2.not_ge (hn i))
  have ht (i : Wall) : 0 ≤ g.tip i := (hh i).2.1
  obtain ⟨hl,hr,hd⟩ := g.reduced hg ht
  have hp (i : Wall) (hz : g.tip i = 0) : 0 < coord i (g.pt (-3)) := by
    have hu : Inside ⟨8,1,6⟩ := by intro j; cases j <;> norm_num [coord]
    have hv : 0 < form g i ⟨8,1,6⟩ :=
      strict (discr hg i) (hh i).1 (ht i) (hh i).2.2.1 hu
    have he : form g i (spin (-3) 1) = coord i (g.pt (-3)) := by
      rw [form_spin]
      simp only [pt,num,den,mul_one]
    rw [←he]
    norm_num [form,hz,spin] at hv ⊢
    exact hv
  have hm := hp .frame1 (by simp [tip,hl,hr])
  have hv := hp .curvature (by simp [tip,hd])
  intro x
  rw [spin_one]
  exact g.reduced_pt hg ht (by norm_num : (-3:ℝ) < -2) hm hv x

/-- The three boundary vectors at 0, 1, and -1 span wall space. -/
theorem terminal_form (hg : g.Valid) (hy : Inside Y) (hn : ∀ i, 0 ≤ form g i Y)
    (i : Wall) (Z : W) : form g i Z = coord i Z := by
  have hp (x : ℝ) : form g i (spin x 1) = coord i (spin x 1) := by
    rw [form_spin]
    simpa only [pt,num,den,mul_one] using congrArg (coord i) (terminal_pt hg hy hn x)
  calc
    form g i Z = -Z.m * form g i (spin 0 1) +
        ((2*Z.m+2*Z.u+Z.v)/4) * form g i (spin 1 1) +
        ((2*Z.m+2*Z.u+3*Z.v)/4) * form g i (spin (-1) 1) := by
      simp only [form,spin]
      ring
    _ = coord i Z := by
      rw [hp,hp,hp]
      cases i <;> simp only [spin,coord] <;> ring

end Root

open Root in
theorem reduction {h : Basis2} {q p s : ℝ} (hh : h.Valid) (hin : Inside (h.leg q p s)) :
    ∃ F : Basis2 → ℕ, ∀ g : Basis2, g.Valid →
      ((∀ i : Wall, 0 ≤ coord i (g.leg q p s)) → ∀ x, g.pt x = h.pt x) ∧
      ∀ i : Wall, coord i (g.leg q p s) < 0 → F (g.mirror i) < F g := by
  refine ⟨fun g => (Root.mass (g.comp h.adj)).toNat,?_⟩
  intro g hg
  have hk := comp_valid hg (adj_valid hh)
  constructor
  · intro hn x
    have hu (i : Wall) : 0 ≤ form (g.comp h.adj) i (h.leg q p s) := by
      rw [transfer_leg hh]
      exact hn i
    have he (i : Wall) : coord i (g.pt x) = coord i (h.pt x) := by
      rw [←transfer_pt hh]
      exact terminal_form hk hin hu i _
    have hw (A B : W) (h : ∀ i, coord i A = coord i B) : A = B := by
      cases A
      cases B
      exact W.mk.injEq _ _ _ _ _ _ |>.mpr ⟨h .frame1,h .frame3,h .curvature⟩
    exact hw _ _ he
  · intro i hi
    simp only [mirror_comp]
    exact decrease hk hin (by rwa [transfer_leg hh])

end Bianchi51
