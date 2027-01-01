module
public import Transition.WeylTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # Signed transfers for both Weyl contractions -/

def transfer (s : Degree) (m : ℝ) :=
  -factor m * slope s (1-m) / slope s (1+m)

theorem transfer_eq (s : Degree) {m : ℝ} (hm : 0 < m) (hm₂ : m < 2) :
    contrast s (1-m) 0 m 1 0 (-1) 0 0 (-2) /
      contrast s (1+m) 0 m (-1) 0 1 0 0 0 = transfer s m := by
  rw [transmitted s hm hm₂,received s hm,transfer]

theorem incoming_slope (s : Degree) {m : ℝ} (hm : 0 < m) :
    slope s (1+m) ≠ 0 :=
  nonzero_slope s (by linarith) (by linarith) (by linarith) (by linarith)

theorem transfer_quad {m : ℝ} (hm : 0 < m) :
    transfer .quad m = (1-m)*(4-m)/((1+m)*(4+m)) * (factor m)^2 := by
  have hi := base_pos (1+m)
  have ho := base_pos (1-m)
  dsimp only [transfer,slope,factor]
  rw [show 1-m-1 = -m by ring, show 1+m-1 = m by ring,
      show 1+m+3 = 4+m by ring]
  field_simp
  ring

private theorem sqrt_flat {a : ℝ} (ha : 0 < a+1) :
    √(flatFactor a) = |a-1| * (a+1) * √(base a) / 2 := by
  rw [flatFactor, Real.sqrt_div (by have := base_pos a; positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq ha.le]
  rw [show (4:ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)]

theorem cube_slope_eq {a : ℝ} (ha : 0 < a+1) (h : a-1 ≠ 0) :
    slope .cube a = slope .quad a * (-3*|a-1|/(16*(a+1)*√(base a))) := by
  have hb := base_pos a
  have hs := Real.sqrt_pos.mpr hb
  have hn := abs_pos.mpr h
  dsimp only [slope]
  rw [sqrt_flat ha, flatFactor]
  field_simp
  rw [sq_abs]
  ring

theorem transfer_cube {m : ℝ} (hm : 0 < m) (hm₂ : m < 2) :
    transfer .cube m = transfer .quad m * (2+m)/(2-m) * √(factor m) := by
  have hi := base_pos (1+m)
  have ho := base_pos (1-m)
  have ht : 0 < 2-m := by linarith
  have hg := incoming_slope .quad hm
  have his := Real.sqrt_pos.mpr hi
  have hos := Real.sqrt_pos.mpr ho
  unfold transfer
  rw [cube_slope_eq (by linarith : 0 < 1-m+1) (by linarith),
    cube_slope_eq (by linarith : 0 < 1+m+1) (by linarith)]
  rw [show 1-m-1 = -m by ring, show 1+m-1 = m by ring,
    abs_neg, abs_of_pos hm, show 1-m+1 = 2-m by ring, show 1+m+1 = 2+m by ring]
  rw [show √(factor m) = √(base (1+m))/√(base (1-m)) from Real.sqrt_div hi.le _]
  field_simp

theorem transfer_quad_lt_one {m : ℝ} (hm : 0 < m) (h₂ : m < 2) :
    |transfer .quad m| < 1 := by
  have hb := base_pos (1-m)
  have ht : 0 < 4-m^2 := by nlinarith
  have hp : 0 < 2*m*(m^4+28*m^2+16) := by positivity
  have hq : 0 < 2*(4-m^2)^2*(m^2+4) := by positivity
  rw [transfer_quad hm, abs_lt]
  unfold factor
  constructor
  · field_simp
    unfold base
    linarith only [hq]
  · field_simp
    unfold base
    linarith only [hp]

theorem transfer_quad_three_halves :
    transfer .quad (3/2) = -(1/11)*(37/13)^2 := by
  rw [transfer_quad (by norm_num : (0:ℝ) < 3/2)]
  norm_num [factor,base]

theorem transfer_cube_three_halves :
    transfer .cube (3/2) = -(7/11)*(37/13)^2 * √(37/13) := by
  rw [transfer_cube (by norm_num : (0:ℝ) < 3/2) (by norm_num),
    transfer_quad_three_halves, show factor (3/2) = 37/13 by norm_num [factor,base]]
  ring

theorem cube_large :
    transfer .cube (3/2) < -(8 * (17/16)) := by
  rw [transfer_cube_three_halves]
  have hs : (33/20 : ℝ) < √(37/13) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

end Transition.Weyl

