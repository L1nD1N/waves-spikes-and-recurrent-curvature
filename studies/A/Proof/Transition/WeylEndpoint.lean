module
public import Transition.WeylProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # Exact coefficients on the two Kasner ends -/

def base (a : ℝ) : ℝ := 3 + a^2
def flatFactor (a : ℝ) : ℝ := (a-1)^2 * (a+1)^2 * base a / 4

def slope (s : Degree) (a : ℝ) : ℝ :=
  match s with
  | .quad => 2*a*(a+3) / ((a-1)*base a)
  | .cube => -3*a*(a-1)^3*(a+1)^2*(a+3) / (64 * flatFactor a * √(flatFactor a))

def weight (s : Degree) (a : ℝ) : ℝ :=
  match s with
  | .quad => 4 / ((a+1)*(a+3))
  | .cube => 2 / ((a-1)*(a+3))

theorem base_pos (a : ℝ) : 0 < base a := by
  unfold base
  positivity

theorem F_zero (a : ℝ) : F a 0 = flatFactor a := by
  dsimp [F,flatFactor,base,electric,magnetic,dot,b,j,d]
  ring

theorem F_pos {a : ℝ} (h₁ : a-1 ≠ 0) (h₂ : a+1 ≠ 0) : 0 < F a 0 := by
  rw [F_zero, flatFactor]
  have := base_pos a
  positivity

theorem zero_electric_variation (a H : ℝ) : de a 0 0 H 0 = 0 := by
  simp [de,dj]

theorem DF_zero (a H X : ℝ) : DF a 0 (de a 0 0 H 0) (dm a 0 0 H X) = 0 := by
  simp [DF,zero_electric_variation,dot]

theorem DG_zero (a H X : ℝ) :
    DG a 0 (de a 0 0 H 0) (dm a 0 0 H X) =
      a*(a-1)*(a+1)^2*(a+3)/2 * H + 2*a*(a-1)*(a+1)*X := by
  rw [zero_electric_variation]
  dsimp [DG,dot,electric,magnetic,dm,dj,b,j,d]
  ring

theorem DJ_zero (a H X : ℝ) :
    DJ a 0 (de a 0 0 H 0) (dm a 0 0 H X) =
      -3*a*(a-1)^3*(a+1)^2*(a+3)/64 * H - 3*a*(a-1)^2*(a+1)^2/32 * X := by
  rw [zero_electric_variation]
  dsimp [DJ,dot,electric,magnetic,dm,dj,b,j,d]
  ring

theorem dClock_zero (a H X l : ℝ) : dClock a 0 0 H 0 X l = -l := by
  simp [dClock, DF_zero]

theorem clockRate_zero (a m T : ℝ) : clockRate a 0 m T = base a := by
  simp [clockRate, dClock_zero, base]

/-- At the pure Kasner background the two independent magnetic directions
are the curvature direction H and the spatial curl direction X. -/
theorem dRead_zero (s : Degree) {a : ℝ}
    (h₁ : a-1 ≠ 0) (h₂ : a+1 ≠ 0) (h₃ : a+3 ≠ 0) (H X : ℝ) :
    dRead s a 0 0 H 0 X = slope s a * (H + weight s a * X) := by
  have hb := base_pos a
  have hf := F_pos h₁ h₂
  rw [F_zero] at hf
  have hs := Real.sqrt_pos.mpr hf
  cases s with
  | quad =>
    simp only [dRead, rate, DF_zero, DG_zero, F_zero, slope, weight, mul_zero,
      zero_div, sub_zero, flatFactor]
    field_simp
    ring
  | cube =>
    simp only [dRead, rate, DF_zero, DJ_zero, F_zero, slope, weight, mul_zero,
      zero_div, sub_zero]
    field_simp
    ring

/-- This is the endpoint expression for a transverse direction with
vanishing da and spatial Hessian. It includes the curvature clock correction. -/
theorem contrast_zero (s : Degree) {a : ℝ}
    (h₁ : a-1 ≠ 0) (h₂ : a+1 ≠ 0) (h₃ : a+3 ≠ 0) (m T H X p : ℝ) :
    contrast s a 0 m T 0 H 0 X p =
      slope s a * (H + weight s a * X + 2*m*T*p / base a) := by
  simp only [contrast, project, clockRate_zero, neg_zero, dClock_zero,
    dRead_zero s h₁ h₂ h₃]
  ring

theorem nonzero_slope (s : Degree) {a : ℝ}
    (ha : a ≠ 0) (h₁ : a-1 ≠ 0) (h₂ : a+1 ≠ 0) (h₃ : a+3 ≠ 0) :
    slope s a ≠ 0 := by
  have hb := base_pos a
  have hf := F_pos h₁ h₂
  rw [F_zero] at hf
  cases s <;> unfold slope <;> positivity

def factor (m : ℝ) := base (1+m) / base (1-m)

theorem factor_pos (m : ℝ) : 0 < factor m :=
  div_pos (base_pos _) (base_pos _)

theorem clock_correction (m : ℝ) : -1 + 2*m*1*(-2)/base (1-m) = -factor m := by
  have := base_pos (1-m)
  unfold factor
  field_simp
  unfold base
  ring

/-- The factor left by the transverse mode after the free Kasner part is
removed, evaluated directly from the two diagonal trace derivatives. -/
theorem transmitted (s : Degree) {m : ℝ}
    (hm : 0 < m) (hm₂ : m < 2) :
    contrast s (1-m) 0 m 1 0 (-1) 0 0 (-2) =
      -factor m * slope s (1-m) := by
  rw [contrast_zero s (by linarith : 1-m-1 ≠ 0) (by linarith) (by linarith)]
  simp only [mul_zero,add_zero,clock_correction]
  ring

theorem received (s : Degree) {m : ℝ} (hm : 0 < m) :
    contrast s (1+m) 0 m (-1) 0 1 0 0 0 = slope s (1+m) := by
  rw [contrast_zero s (by linarith : 1+m-1 ≠ 0) (by linarith) (by linarith)]
  simp

end Transition.Weyl

