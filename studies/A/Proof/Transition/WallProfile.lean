module
public import Transition.WallODE
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! The exact Taub profile in translated logarithmic areal time.
No sign condition on m is needed for the differential identities. -/

def taubT (m t : ℝ) : ℝ := Real.tanh (m*t)
def taubS (m t : ℝ) : ℝ := (Real.cosh (m*t))⁻¹
def waveNumber (κ t : ℝ) : ℝ := κ * Real.exp (-t)

theorem waveNumber_pos {κ : ℝ} (hκ : 0 < κ) (t : ℝ) : 0 < waveNumber κ t :=
  mul_pos hκ (Real.exp_pos _)

theorem taub_unit (m t : ℝ) : taubS m t ^ 2 + taubT m t ^ 2 = 1 := by
  have hc := Real.cosh_pos (m*t)
  rw [taubS,taubT,Real.tanh_eq_sinh_div_cosh]
  field_simp
  linear_combination -Real.cosh_sq_sub_sinh_sq (m*t)

theorem taub_profile (m : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (t : ℝ) :
    ProfileAt m (taubT m) (taubS m) (waveNumber κ) t := by
  have hd : HasDerivAt (fun s => m*s) m t := by
    simpa using (hasDerivAt_id' t).const_mul m
  have hc := (Real.hasDerivAt_cosh (m*t)).comp t hd
  have hs := (Real.hasDerivAt_sinh (m*t)).comp t hd
  have hp := Real.cosh_pos (m*t)
  refine ⟨?_,?_,?_,taub_unit m t,mul_ne_zero hκ (Real.exp_pos _).ne'⟩
  · have he : taubT m = (fun s => Real.sinh (m*s) / Real.cosh (m*s)) := by
      funext s
      exact Real.tanh_eq_sinh_div_cosh _
    rw [he]
    convert! hs.div hc hp.ne' using 1
    simp only [Function.comp_apply,taubS]
    field_simp
    linear_combination -m * Real.cosh_sq_sub_sinh_sq (m*t)
  · convert! hc.inv hp.ne' using 1
    simp only [Function.comp_apply,taubS,taubT,Real.tanh_eq_sinh_div_cosh]
    field_simp
  · convert! ((hasDerivAt_id' t).neg.exp.const_mul κ) using 1
    simp only [waveNumber,Pi.neg_apply]
    ring

end Transition.Wall
