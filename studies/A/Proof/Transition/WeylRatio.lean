module
public import Transition.WeylTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl
open Real

/-! # The transverse mode of order three halves

The fixed input frequency is 1/2. All estimates at this frequency use
rational bounds for the sine and cosine.
-/

def psi (z : ℝ) := cos z + z*sin z
def omega (z : ℝ) := z^2 * cos z

def incoming (s : Degree) (z : ℝ) : ℝ :=
  (1-z^2/3)*cos z + z*sin z - weight s (5/2) * z^2 * psi z / 3

def raw (s : Degree) : ℝ := transfer s (3/2) / incoming s (1/2)

theorem incoming_eq (s : Degree) (z : ℝ) :
    contrast s (5/2) 0 (3/2) (-1) 0 (psi z - omega z/3) 0
      (-z^2*psi z/3) 0 = slope s (5/2) * incoming s z := by
  rw [contrast_zero s (by norm_num : (5/2:ℝ)-1 ≠ 0) (by norm_num) (by norm_num)]
  unfold incoming psi omega
  ring

theorem half_trig :
    7/8 ≤ cos (1/2) ∧ cos (1/2) ≤ 22/25 ∧
    23/48 ≤ sin (1/2) ∧ sin (1/2) ≤ 1/2 := by
  have hc : 7/8 ≤ cos (1/2) := by
    linarith [one_sub_sq_div_two_le_cos (x := 1/2)]
  have hs : 23/48 ≤ sin (1/2) := by
    linarith [sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 1/2)]
  refine ⟨hc, ?_, hs, sin_le (by norm_num)⟩
  nlinarith [sin_sq_add_cos_sq (1/2)]

theorem incoming_bounds (s : Degree) :
    1 < incoming s (1/2) ∧ incoming s (1/2) < 17/16 := by
  obtain ⟨hc,hc',hs,hs'⟩ := half_trig
  cases s <;> dsimp only [incoming,weight,psi] <;> constructor <;> linarith

theorem raw_quad : |raw .quad| < 1 := by
  have hi := (incoming_bounds .quad).1
  have hp : 0 < incoming .quad (1/2) := by linarith
  rw [raw,abs_div,abs_of_pos hp,div_lt_iff₀ hp,one_mul]
  exact (transfer_quad_lt_one (by norm_num : (0:ℝ) < 3/2) (by norm_num)).trans hi

theorem raw_cube : raw .cube < -8 := by
  obtain ⟨hi,hi'⟩ := incoming_bounds .cube
  rw [raw,div_lt_iff₀ (by linarith : 0 < incoming .cube (1/2))]
  linarith [cube_large]

/-- Opposite gain inequalities for the same incoming normalization. -/
theorem raw_gains : |raw .quad| < 1 ∧ 8 < |raw .cube| := by
  exact ⟨raw_quad, lt_of_lt_of_le (by linarith [raw_cube]) (neg_le_abs (raw .cube))⟩

end Transition.Weyl

