module
public import Bianchi32.ChamberForms

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology

/-- Removing roots of all nonzero integral quadratics (including linear
polynomials) suffices for *every* vertex and *every* reflected direction. -/
def Nonquad (q : ℝ) : Prop :=
  ∀ a b c : ℤ, (a : ℝ)*q^2 + b*q + c = 0 → a = 0 ∧ b = 0 ∧ c = 0

variable {q x : ℝ} {g : Basis2}

theorem Nonquad.transform (hq : Nonquad q) (hg : g.Valid)
    (a b c : ℤ)
    (h : (a : ℝ)*g.num q^2 + b*g.num q*g.den q + c*g.den q^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let A := a*g.a^2+b*g.a*g.c+c*g.c^2
  let B := 2*a*g.a*g.b+b*(g.a*g.d+g.b*g.c)+2*c*g.c*g.d
  let C := a*g.b^2+b*g.b*g.d+c*g.d^2
  have hh : (A:ℝ)*q^2 + B*q + C = 0 := by
    unfold A B C
    push_cast
    unfold Basis2.num Basis2.den at h
    linear_combination h
  obtain ⟨hA,hB,hC⟩ := hq A B C hh
  simp only [A,B,C] at hA hB hC
  unfold Basis2.Valid at hg
  refine ⟨?_,?_,?_⟩
  · linear_combination g.d^2*hA - g.d*g.c*hB + g.c^2*hC - a*hg
  · linear_combination -2*g.b*g.d*hA + (g.a*g.d+g.b*g.c)*hB - 2*g.a*g.c*hC - b*hg
  · linear_combination g.b^2*hA - g.a*g.b*hB + g.a^2*hC - c*hg

theorem Nonquad.den (hq : Nonquad q) (hg : g.Valid) : g.den q ≠ 0 := by
  intro h
  have hh := hq.transform hg 0 0 1 (by simp [h])
  exact one_ne_zero hh.2.2

theorem Nonquad.frac (hq : Nonquad q) (hg : g.Valid) : Nonquad (g.frac q) := by
  intro a b c h
  apply hq.transform hg a b c
  have hd := hq.den hg
  unfold Basis2.frac at h
  field_simp at h
  linear_combination h

theorem Nonquad.focus (hq : Nonquad q) : Nonquad (Aim.focus q) := by
  let s : Basis2 := ⟨0,-1,1,0⟩
  have h : s.Valid := by norm_num [s,Basis2.Valid]
  simpa [s,Aim.focus,Basis2.frac,Basis2.num,Basis2.den] using hq.frac h

theorem Nonquad.linear (hq : Nonquad q) (hg : g.Valid)
    (a b c : ℤ)
    (h : (a:ℝ)*(g.pt q).m + b*(g.pt q).u + c*(g.pt q).v = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hh := hq.transform hg a (2*b-2*c) (b-a) (by
    simp only [Basis2.pt,spin] at h
    push_cast
    linear_combination h)
  omega

theorem Nonquad.regular (hq : Nonquad q) (hg : g.Valid) :
    Regular (unitDir (g.pt q)) := by
  have hh := g.height_pos hg q
  refine ⟨?_,?_,?_,?_⟩
  · rw [unitDir,height_mul,inv_mul_cancel₀ hh.ne']
  · have he (t : ℝ) (P : W) : gram (mulW t P) (mulW t P) = t^2 * gram P P := by
      rw [chamber_square,chamber_square]
      unfold mulW
      ring
    rw [unitDir,he,Basis2.pt,spin_gram,mul_zero]
  · have hn : (g.pt q).m + 2*(g.pt q).u ≠ 0 := by
      intro h
      have hh' := hq.linear hg 1 2 0 (by simpa using h)
      exact one_ne_zero hh'.1
    have he (t : ℝ) (P : W) : X (mulW t P) = t * X P := by
      unfold X mulW
      ring
    rw [unitDir,he]
    exact mul_ne_zero (inv_ne_zero hh.ne') (div_ne_zero (neg_ne_zero.mpr hn) (by norm_num))
  · intro i
    rw [unitDir,coord_mul]
    apply mul_ne_zero (inv_ne_zero hh.ne')
    intro h
    cases i
    · exact one_ne_zero (hq.linear hg 1 0 0 (by simpa [coord] using h)).1
    · exact one_ne_zero (hq.linear hg 0 1 0 (by simpa [coord] using h)).2.1
    · exact one_ne_zero (hq.linear hg 0 0 1 (by simpa [coord] using h)).2.2

theorem Nonquad.separation (hq : Nonquad q) (hg : g.Valid)
    {i j : Wall} (hi : g.tip i < 0) (hne : j ≠ i) :
    (g.tip i:ℝ)*coord j (g.pt q) ≠ (g.tip j:ℝ)*coord i (g.pt q) := by
  intro h
  set a := g.tip i
  set b := g.tip j
  have hn := ne_of_lt hi
  cases i <;> cases j <;> try exact hne rfl
  all_goals simp only [coord] at h
  · exact hn (hq.linear hg (-b) a 0 (by push_cast; linear_combination h)).2.1
  · exact hn (hq.linear hg (-b) 0 a (by push_cast; linear_combination h)).2.2
  · exact hn (hq.linear hg a (-b) 0 (by push_cast; linear_combination h)).1
  · exact hn (hq.linear hg 0 (-b) a (by push_cast; linear_combination h)).2.2
  · exact hn (hq.linear hg a 0 (-b) (by push_cast; linear_combination h)).1
  · exact hn (hq.linear hg 0 a (-b) (by push_cast; linear_combination h)).2.1

end Bianchi32.Chamber
