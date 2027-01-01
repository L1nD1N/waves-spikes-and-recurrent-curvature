module
public import Bianchi32.ChamberBase
public import Mathlib.Tactic.IntervalCases

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology

/-! The integral form model for unfolding. Instead of tiling the entire
half-plane, reduce a single prescribed vertex at each successive first
hit. The rows of the matrix give a pair of vectors in the square lattice.
The weight of this pair strictly decreases until the endpoint is in the
closed chamber, where an elementary determinant estimate classifies it. -/

structure Basis2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

/-- The projective boundary, in homogeneous coordinates. -/
def spin (x y : ℝ) : W := ⟨x^2-y^2, y^2+2*x*y, -2*x*y⟩

theorem spin_one (x : ℝ) : spin x 1 = hp x 0 := by
  simp [spin,hp]

theorem spin_height (x y : ℝ) : height (spin x y) = (x^2+x*y+y^2)/3 := by
  unfold height spin
  ring

theorem spin_gram (x y : ℝ) : gram (spin x y) (spin x y) = 0 := by
  rw [chamber_square]
  unfold spin
  ring

theorem spin_chart (x : ℝ) {y : ℝ} (hy : y ≠ 0) :
    spin x y = mulW (y^2) (hp (x/y) 0) := by
  simp only [spin,mulW,hp,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

theorem coord_joint (i : Wall) (Y P : W) (t : ℝ) :
    coord i (joint Y P t) = coord i Y + t*coord i P := by
  cases i <;> rfl

theorem coord_mul (i : Wall) (t : ℝ) (P : W) :
    coord i (mulW t P) = t*coord i P := by
  cases i <;> rfl

theorem height_mul (t : ℝ) (P : W) : height (mulW t P) = t*height P := by
  unfold height mulW
  ring

theorem unitDir_mul {t : ℝ} (ht : t ≠ 0) (P : W) : unitDir (mulW t P) = unitDir P := by
  unfold unitDir
  rw [height_mul,mul_inv]
  simp only [mulW,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

theorem reflect_mul (i : Wall) (t : ℝ) (P : W) :
    reflect i (mulW t P) = mulW t (reflect i P) := by
  cases i <;> simp only [reflect,mulW,W.mk.injEq] <;> ring_nf <;> simp

theorem reflect_joint (i : Wall) (Y P : W) (t : ℝ) :
    reflect i (joint Y P t) = joint (reflect i Y) (reflect i P) t := by
  cases i <;> simp only [reflect,joint,W.mk.injEq] <;> ring_nf <;> simp

namespace Basis2
variable (g : Basis2)

def Valid : Prop := (g.a*g.d-g.b*g.c)^2 = 1

def num (x : ℝ) := g.a*x+g.b
def den (x : ℝ) := g.c*x+g.d
def pt (x : ℝ) := spin (g.num x) (g.den x)
def frac (x : ℝ) := g.num x / g.den x

def row1 := g.a^2+g.b^2
def row2 := g.c^2+g.d^2
def dot := g.a*g.c+g.b*g.d

/-- Integral coordinates of the homogeneous image of the right vertex. -/
def tip : Wall → ℤ
  | .frame1 => g.row1 - g.row2
  | .frame3 => g.row2 + 2*g.dot
  | .curvature => -2*g.dot

def mirror : Wall → Basis2
  | .frame1 => ⟨g.c,g.d,g.a,g.b⟩
  | .frame3 => ⟨-g.a-g.c,-g.b-g.d,g.c,g.d⟩
  | .curvature => ⟨-g.a,-g.b,g.c,g.d⟩

theorem valid_mirror (hg : g.Valid) (i : Wall) : (g.mirror i).Valid := by
  unfold Valid at *
  cases i <;> simp only [mirror] <;> linear_combination hg

theorem pt_mirror (i : Wall) (x : ℝ) :
    (g.mirror i).pt x = reflect i (g.pt x) := by
  cases i <;> simp only [mirror,pt,num,den,spin,reflect,W.mk.injEq] <;>
    push_cast <;> refine ⟨?_,?_,?_⟩ <;> ring

theorem height_pos (hg : g.Valid) (x : ℝ) : 0 < height (g.pt x) := by
  have hn : g.num x ≠ 0 ∨ g.den x ≠ 0 := by
    by_contra! h
    have hh : (g.a:ℝ)*g.d - g.b*g.c = 0 := by
      unfold num den at h
      linear_combination (g.a:ℝ)*h.2 - (g.c:ℝ)*h.1
    have hd : ((g.a:ℝ)*g.d - g.b*g.c)^2 = 1 := by exact_mod_cast hg
    rw [hh] at hd
    norm_num at hd
  rw [pt,spin_height]
  rcases hn with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (g.num x + g.den x)]

theorem through_tip (i : Wall) {q : ℝ} (hq : q ≠ 0) :
    coord i (joint (g.pt q) (g.pt (focus q)) (q^2)) = (1+q^2)*(g.tip i : ℝ) := by
  cases i <;> simp only [coord,joint,pt,num,den,spin,focus,tip,row1,row2,dot] <;>
    push_cast <;> field_simp <;> ring

/-- Weight = 4m + 10u + 9v on the integral representative of the vertex. -/
def weight : ℤ := 4*g.row1 + 6*g.row2 + 2*g.dot

theorem weight_nonneg : 0 ≤ g.weight := by
  unfold weight row1 row2 dot
  nlinarith [sq_nonneg (g.a+g.c),sq_nonneg (g.b+g.d)]

theorem descent (i : Wall) (hi : g.tip i < 0) :
    (g.mirror i).weight.toNat < g.weight.toNat := by
  have he : (g.mirror i).weight = g.weight + 2*g.tip i := by
    cases i <;> simp only [weight,mirror,tip,row1,row2,dot] <;> ring
  have := (g.mirror i).weight_nonneg
  omega


theorem reduced (hg : g.Valid) (hn : ∀ i, 0 ≤ g.tip i) :
    g.row1 = 1 ∧ g.row2 = 1 ∧ g.dot = 0 := by
  have hd : g.row1 * g.row2 - g.dot^2 = 1 := by
    unfold Valid at hg
    unfold row1 row2 dot
    linear_combination hg
  have hm := hn .frame1
  have hu := hn .frame3
  have hv := hn .curvature
  simp only [tip] at hm hu hv
  have hb : 0 ≤ g.row2 := by omega
  have h1 : g.row2 ≤ 1 := by
    by_contra! h
    have hh : 2 ≤ g.row2 := by omega
    nlinarith only [hd, mul_nonneg hm hb, mul_nonneg hu (sub_nonneg.mpr (show
      2*g.dot ≤ g.row2 by omega)), mul_self_le_mul_self (by decide : (0:ℤ) ≤ 2) hh]
  have h0 : g.dot = 0 := by omega
  rw [h0] at hd
  have h2 : g.row2 = 1 := by
    by_contra h
    rw [show g.row2 = 0 by omega] at hd
    norm_num at hd
  rw [h2] at hd
  exact ⟨by linarith,h2,h0⟩

private theorem unit_row (a b : ℤ) (h : a^2+b^2=1) :
    (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  have ha : -1 ≤ a ∧ a ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith
  have hb : -1 ≤ b ∧ b ≤ 1 := by
    constructor <;> by_contra! hn <;> nlinarith
  obtain ⟨_,_⟩ := ha
  obtain ⟨_,_⟩ := hb
  interval_cases a <;> interval_cases b <;> norm_num at h <;> norm_num

/-- At the last corner, positivity on the last incoming segment chooses
the correct one of the four adjacent triangular chambers. -/
theorem reduced_pt (hg : g.Valid) (hn : ∀ i, 0 ≤ g.tip i) {q : ℝ} (hq : q < -2)
    (hm : 0 < (g.pt q).m) (hv : 0 < (g.pt q).v) :
    ∀ x, g.pt x = hp x 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := g.reduced hg hn
  have h4 := unit_row _ _ (show g.a^2+g.b^2=1 from h₁)
  have h5 := unit_row _ _ (show g.c^2+g.d^2=1 from h₂)
  rcases h4 with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
    rcases h5 with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩ <;>
    norm_num [dot,ha,hb,hc,hd] at h₃
  all_goals
    simp only [pt,num,den,spin,hp,ha,hb,hc,hd,Int.cast_zero,Int.cast_one,Int.cast_neg] at hm hv ⊢
    first | nlinarith | intro x; rw [W.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring

end Basis2
end Bianchi32.Chamber
