module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # Diagonal Weyl invariants and their first variations

The arguments E and B are the three diagonal entries of the electric and
magnetic parts in a background orthonormal frame, including a common lapse
factor N². At a diagonal background only the diagonal variations enter the
traces. This file starts from these algebraic traces.
-/

abbrev Triple := ℝ × ℝ × ℝ

def dot (u v : Triple) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def K (E B : Triple) : ℝ := 8 * (dot E E - dot B B)
def P (E B : Triple) : ℝ := 16 * dot E B
def R (E B : Triple) : ℝ := 3 * dot (E*E) B - dot (B*B) B

def K₁ (E B u v : Triple) : ℝ := 16 * (dot E u - dot B v)
def P₁ (E B u v : Triple) : ℝ := 16 * (dot u B + dot E v)
def R₁ (E B u v : Triple) : ℝ := 6 * dot (E*B) u + 3 * dot (E*E-B*B) v

/-- Normalized imaginary traces of orders two and three. -/
inductive Degree
  | quad
  | cube
  deriving DecidableEq

open Degree

def ratio (j : Degree) (F G H : ℝ) : ℝ :=
  match j with
  | quad => G / F
  | cube => H / (F * √F)

/-- Differential of the ratio in a specified direction. -/
def rate (j : Degree) (F G H f g h : ℝ) : ℝ :=
  match j with
  | quad => (g - G * f / F) / F
  | cube => (h - 3/2 * H * f / F) / (F * √F)

def read (j : Degree) (E B : Triple) : ℝ := ratio j (K E B) (P E B) (R E B)

def first (j : Degree) (E B u v : Triple) : ℝ :=
  rate j (K E B) (P E B) (R E B) (K₁ E B u v) (P₁ E B u v) (R₁ E B u v)

variable {E B : ℝ → Triple} {u v : Triple} {x : ℝ}

theorem dot_deriv (he : HasDerivAt E u x) (hb : HasDerivAt B v x) :
    HasDerivAt (fun t => dot (E t) (B t)) (dot u (B x) + dot (E x) v) x := by
  have e₁ : HasDerivAt (fun t => (E t).1) u.1 x := he.fst
  have e₂ : HasDerivAt (fun t => (E t).2.1) u.2.1 x := he.snd.fst
  have e₃ : HasDerivAt (fun t => (E t).2.2) u.2.2 x := he.snd.snd
  have b₁ : HasDerivAt (fun t => (B t).1) v.1 x := hb.fst
  have b₂ : HasDerivAt (fun t => (B t).2.1) v.2.1 x := hb.snd.fst
  have b₃ : HasDerivAt (fun t => (B t).2.2) v.2.2 x := hb.snd.snd
  convert ((e₁.fun_mul b₁).fun_add (e₂.fun_mul b₂)).fun_add
    (e₃.fun_mul b₃) using 1
  · rfl
  dsimp [dot]
  ring

theorem K_deriv (he : HasDerivAt E u x) (hb : HasDerivAt B v x) :
    HasDerivAt (fun t => K (E t) (B t)) (K₁ (E x) (B x) u v) x := by
  convert ((dot_deriv he he).fun_sub (dot_deriv hb hb)).const_mul 8 using 1
  · rfl
  dsimp [K₁, dot]
  ring

theorem P_deriv (he : HasDerivAt E u x) (hb : HasDerivAt B v x) :
    HasDerivAt (fun t => P (E t) (B t)) (P₁ (E x) (B x) u v) x :=
  (dot_deriv he hb).const_mul 16

theorem R_deriv (he : HasDerivAt E u x) (hb : HasDerivAt B v x) :
    HasDerivAt (fun t => R (E t) (B t)) (R₁ (E x) (B x) u v) x := by
  convert ((dot_deriv (he.fun_mul he) hb).const_mul 3).fun_sub
    (dot_deriv (hb.fun_mul hb) hb) using 1
  · rfl
  dsimp [R₁, dot]
  ring

theorem ratio_deriv {F G H : ℝ → ℝ} {f g h : ℝ} (j : Degree)
    (hf : HasDerivAt F f x) (hg : HasDerivAt G g x) (hh : HasDerivAt H h x)
    (hp : 0 < F x) :
    HasDerivAt (fun t => ratio j (F t) (G t) (H t))
      (rate j (F x) (G x) (H x) f g h) x := by
  cases j with
  | quad =>
    convert hg.fun_div hf hp.ne' using 1
    · rfl
    dsimp [rate]
    field_simp
  | cube =>
    have hs := Real.sqrt_pos.mpr hp
    have hd : HasDerivAt (fun t => F t * √(F t)) (3/2 * f * √(F x)) x := by
      convert hf.fun_mul (hf.sqrt hp.ne') using 1
      field_simp
      nlinarith [congrArg (fun r => f * r) (Real.sq_sqrt hp.le)]
    convert hh.fun_div hd (mul_pos hp hs).ne' using 1
    · rfl
    dsimp [rate]
    field_simp

theorem read_deriv (j : Degree) (he : HasDerivAt E u x) (hb : HasDerivAt B v x)
    (hp : 0 < K (E x) (B x)) :
    HasDerivAt (fun t => read j (E t) (B t)) (first j (E x) (B x) u v) x :=
  ratio_deriv j (K_deriv he hb) (P_deriv he hb) (R_deriv he hb) hp

/-- The clock is log of the unscaled Kretschmann contraction.
Here λ is the variation of log(N⁴). -/
def clock (E B u v : Triple) (l : ℝ) := K₁ E B u v / K E B - l

theorem clock_deriv {L : ℝ → ℝ} {l : ℝ}
    (he : HasDerivAt E u x) (hb : HasDerivAt B v x)
    (hp : 0 < K (E x) (B x)) (hl : HasDerivAt L l x) :
    HasDerivAt (fun t => Real.log (K (E t) (B t)) - L t)
      (clock (E x) (B x) u v l) x :=
  ((K_deriv he hb).log hp.ne').fun_sub hl

/-- Subtract the time displacement needed to keep the curvature clock fixed. -/
def project (clockTime readTime clockVar readVar : ℝ) : ℝ :=
  readVar - readTime / clockTime * clockVar

theorem project_shift {x : ℝ} (hx : x ≠ 0) (y p q s : ℝ) :
    project x y (p + s*x) (q + s*y) = project x y p q := by
  unfold project
  field_simp
  ring

end Transition.Weyl

