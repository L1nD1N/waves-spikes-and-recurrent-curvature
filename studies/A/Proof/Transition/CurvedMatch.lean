module
public import Transition.CurvedDiagonal
public import Transition.CurvedReference
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Wall
open scoped Real Topology

/-! The two real phase components of the interior formulas reduce to
the Taub experiment with the same frequency and wave. -/

variable {κ t : ℝ}

theorem height_ne (t : ℝ) : (3/2:ℝ)*taubS (3/2) t ≠ 0 :=
  (show 0 < (3/2:ℝ) * (Real.cosh (3/2*t))⁻¹ by positivity).ne'

theorem speed_ref (t : ℝ) :
    speed (ref (3/2) t) = Weyl.clockRate (Weyl.speed (3/2) (taubT (3/2) t))
      ((3/2*taubS (3/2) t)^2) (3/2) (taubT (3/2) t) := by
  obtain ⟨hq,hx,hw,hv,hl⟩ := ref_motion t
  rw [speed,hq,hl,clock_diag _ (height_ne t)]
  simp only [de,dm,hx,hw,hv,Pi.zero_apply,zero_div,neg_zero]
  exact Weyl.clock_profile _ _ _ _ _ _ _

theorem regular_ref (h : Weyl.RegularAt t) : Regular (ref (3/2) t) := by
  rw [Regular,speed_ref,(ref_motion t).1,traces_diag]
  simp only [Weyl.K_profile]
  exact h

theorem response_real (s : Weyl.Degree) (hk : 0 < κ) (t : ℝ) :
    response s (ref (3/2) t) κ (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t))
      false = Weyl.measured s κ t := by
  obtain ⟨hq,hx,hw,hv,hl⟩ := ref_motion t
  obtain ⟨hx',hw',he',hb',hl'⟩ := ref_real hk t
  have H := height_ne t
  dsimp only [response,speed]
  rw [hq,hl,hl',clock_diag _ H,rate_diag _ _ H,clock_diag _ H,rate_diag _ _ H]
  simp only [de,dm,hx,hw,hv,Pi.zero_apply,zero_div,neg_zero,hx',hw',he',hb']
  exact (Weyl.measured_projection s hk t).symm

private theorem zero_clock (a H : ℝ) :
    Weyl.clock (Weyl.electric a (H^2)) (H • Weyl.magnetic a (H^2))
      (Weyl.de a (H^2) 0 0 0) (H • Weyl.dm a (H^2) 0 0 0) 0 = 0 := by
  simp [Weyl.clock,Weyl.K₁,Weyl.de,Weyl.dj,Weyl.dm,Weyl.dot]

private theorem zero_rate (s : Weyl.Degree) (a H : ℝ) :
    Weyl.first s (Weyl.electric a (H^2)) (H • Weyl.magnetic a (H^2))
      (Weyl.de a (H^2) 0 0 0) (H • Weyl.dm a (H^2) 0 0 0) = 0 := by
  cases s <;> simp [Weyl.first,Weyl.rate,Weyl.K₁,Weyl.P₁,Weyl.R₁,Weyl.de,Weyl.dj,Weyl.dm,Weyl.dot]

theorem response_imag (s : Weyl.Degree) (hk : 0 < κ) (t : ℝ) :
    response s (ref (3/2) t) κ (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t))
      true = 0 := by
  obtain ⟨hx,hw,he,hb,hl⟩ := ref_imag hk t
  have H := height_ne t
  dsimp only [response]
  rw [(ref_motion t).1,hl,clock_diag _ H,rate_diag _ _ H,rate_diag _ _ H]
  simp only [de,dm,hx,hw,he,hb,zero_clock,zero_rate,Weyl.project,mul_zero,sub_zero]

theorem contrast_ref (s : Weyl.Degree) (hk : 0 < κ) (t : ℝ) :
    contrast s (ref (3/2) t) κ (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t))
      = (Weyl.measured s κ t : ℂ) := by
  rw [contrast,response_real s hk,response_imag s hk,Complex.ofReal_zero,mul_zero,add_zero]

theorem gradient_ref (s : Weyl.Degree) (hk : 0 < κ) (t : ℝ) :
    gradient s (ref (3/2) t) κ (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t))
      = (Weyl.gradient s κ t : ℂ) := by
  rw [gradient,speed_ref,contrast_ref s hk]
  simp only [ref,Base.e,zero_mul,zero_pow (by decide : 2 ≠ 0),sub_zero,one_mul,
    Weyl.gradient,waveNumber,← Complex.ofReal_mul,div_mul_eq_mul_div]

end Transition.Curved
