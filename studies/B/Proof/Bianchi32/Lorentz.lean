module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Bianchi32

/-! The three wall distances are the coordinates, in the order m,u,v.
The bilinear form below has the opposite sign from the Lorentz form in the text. -/

structure W where
  m : ℝ
  u : ℝ
  v : ℝ

inductive Wall where
  | frame1 | frame3 | curvature

def height (a : W) := (a.m + 2*a.u)/3 + a.v/2
def X (a : W) := -(a.m + 2*a.u)/3
def Z (a : W) := (2*a.m + a.u)/3
def gram (a b : W) : ℝ :=
  height a * height b - (2*X a * X b + X a * Z b + Z a * X b + 2*Z a * Z b)/6

def ray (x z : ℝ) : W := ⟨x + 2*z, -2*x-z, 2+2*x⟩
def joint (a b : W) (t : ℝ) : W :=
  ⟨a.m + t*b.m, a.u + t*b.u, a.v + t*b.v⟩

def reflect : Wall → W → W
  | .frame1, a => ⟨-a.m,a.u+a.m,a.v⟩
  | .frame3, a => ⟨a.m+a.u,-a.u,a.v+2*a.u⟩
  | .curvature, a => ⟨a.m,a.u+2*a.v,-a.v⟩

def coord : Wall → W → ℝ
  | .frame1, a => a.m
  | .frame3, a => a.u
  | .curvature, a => a.v

theorem chamber_square (a : W) :
    gram a a = (a.m*a.u + a.u^2 + a.v*(a.m+2*a.u))/3 + a.v^2/4 := by
  unfold gram height X Z
  ring

theorem chamber_timelike (a : W) (hm : 0 ≤ a.m) (hu : 0 < a.u) (hv : 0 ≤ a.v) :
    0 < gram a a := by
  rw [chamber_square]
  positivity

theorem ray_components (x z : ℝ) :
    height (ray x z) = 1 ∧ X (ray x z) = x ∧ Z (ray x z) = z ∧
      gram (ray x z) (ray x z) = 1-(x^2+x*z+z^2)/3 := by
  simp only [gram,height,X,Z,ray]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem support_formula (a : W) (x z : ℝ) :
    gram a (ray x z) = (2-z)*a.m/6 + (4+x)*a.u/6 + a.v/2 := by
  simp only [gram,height,X,Z,ray]
  ring

theorem ray_flight (a : W) (x z t : ℝ) (hc : x^2+x*z+z^2=3) :
    gram (joint a (ray x z) t) (joint a (ray x z) t) =
       gram a a + 2*t*gram a (ray x z) ∧
    gram (joint a (ray x z) t) (ray x z) = gram a (ray x z) := by
  simp only [gram,height,X,Z,ray,joint]
  constructor
  · linear_combination -t^2/3 * hc
  · linear_combination -t/3 * hc

theorem mirrors (i : Wall) (a b : W) :
    gram (reflect i a) (reflect i b) = gram a b ∧
    coord i (reflect i a) = -coord i a ∧
    reflect i (reflect i a) = a ∧
    (coord i a = 0 → reflect i a = a) := by
  rcases a with ⟨m,u,v⟩
  cases i <;> simp only [reflect,gram,height,X,Z,coord,W.mk.injEq]
  all_goals
    refine ⟨by ring, trivial, ⟨by first | trivial | ring, by ring, by first | trivial | ring⟩, ?_⟩
    intro h
    simp [h]

theorem doppler (i : Wall) (x z : ℝ) (hx : -2 ≤ x) (hi : coord i (ray x z) < 0) :
    1/3 ≤ height (reflect i (ray x z)) ∧ height (reflect i (ray x z)) ≤ 1 := by
  cases i <;> simp only [height,coord,reflect,ray] at * <;> constructor <;> linarith

theorem normal_flip (i : Wall) (x z : ℝ) (hx : -2 ≤ x)
    (hi : coord i (ray x z) < 0) :
    0 < coord i (reflect i (ray x z)) / height (reflect i (ray x z)) := by
  rw [(mirrors i (ray x z) (ray x z)).2.1]
  exact div_pos (neg_pos.mpr hi) (lt_of_lt_of_le (by norm_num) (doppler i x z hx hi).1)

theorem chord (x z ξ : ℝ) (hc : x^2+x*z+z^2=3) :
    let d := 1 + 2*(1+x)/3
    let a := -4 + ξ*(x+4)
    let b := 2 + ξ*(z-2)
    1-(a^2+a*b+b^2)/3 = 3*(ξ-1)*(1-d*ξ) := by
  dsimp only
  linear_combination -ξ^2/3 * hc

theorem chord_exit (x z : ℝ) (hx : -2 ≤ x) :
    let d := 1 + 2*(1+x)/3
    let a := reflect .curvature (ray x z)
    height a = d ∧ X a / d = -4 + (x+4)/d ∧ Z a / d = 2 + (z-2)/d := by
  have hd : (1:ℝ) + 2*(1+x)/3 ≠ 0 := by linarith
  simp only [height,X,Z,reflect,ray]
  refine ⟨by ring, (div_eq_iff hd).mpr ?_, (div_eq_iff hd).mpr ?_⟩ <;>
    rw [add_mul, div_mul_cancel₀ _ hd] <;> ring

/-- Homogeneous coordinates on the upper half-plane. -/
def hp (a b : ℝ) : W := ⟨a^2+b^2-1,1+2*a,-2*a⟩

theorem hp_chart (a b : ℝ) :
    gram (hp a b) (hp a b) = b^2/3 ∧
    reflect .frame3 (hp a b) = hp (-1-a) b ∧
    reflect .curvature (hp a b) = hp (-a) b := by
  rw [chamber_square]
  simp only [reflect,hp,W.mk.injEq]
  refine ⟨by ring, ⟨by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring⟩⟩

theorem hp_inversion (a b : ℝ) (h : a^2+b^2 ≠ 0) :
    let d := a^2+b^2
    let w := hp (a/d) (b/d)
    reflect .frame1 (hp a b) = ⟨d*w.m,d*w.u,d*w.v⟩ := by
  simp only [hp,reflect,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

end Bianchi32

