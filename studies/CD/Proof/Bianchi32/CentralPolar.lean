module
public import Bianchi32.CentralJet

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! Explicit angle lifts on either side of the logarithmic section.
The formula uses a half circle about the given angular center, so it
does not depend on a global branch of either angle. -/

def sine (Y : W) := -X Y / 2
def cosine (Y : W) := (Z Y + X Y/2) / √3
def dot (p : ℝ) (Y : W) := Real.cos p * cosine Y + Real.sin p * sine Y
def cross (p : ℝ) (Y : W) := Real.cos p * sine Y - Real.sin p * cosine Y
def turn (p : ℝ) (Y : W) := p + Real.arctan (cross p Y / dot p Y)

variable {Y P : W} {p a : ℝ}

theorem xy_wave (p : ℝ) : sine (wave p) = Real.sin p ∧ cosine (wave p) = Real.cos p := by
  rw [wave,sine,cosine,(ray_components _ _).2.1,(ray_components _ _).2.2.1]
  constructor <;> field_simp
  ring

theorem dot_wave (p : ℝ) : dot p (wave p) = 1 := by
  rw [dot,(xy_wave p).1,(xy_wave p).2]
  nlinarith only [Real.sin_sq_add_cos_sq p]

theorem cross_wave (p : ℝ) : cross p (wave p) = 0 := by
  rw [cross,(xy_wave p).1,(xy_wave p).2]
  ring

theorem dot_mulW (p a : ℝ) (Y : W) : dot p (mulW a Y) = a * dot p Y := by
  simp only [dot,cosine,sine,mulW,X,Z]
  ring

theorem cross_mulW (p a : ℝ) (Y : W) : cross p (mulW a Y) = a * cross p Y := by
  simp only [cross,cosine,sine,mulW,X,Z]
  ring

@[simp] theorem turn_wave (p : ℝ) : turn p (wave p) = p := by
  simp [turn,cross_wave]

@[simp] theorem turn_scaled (p a : ℝ) : turn p (mulW a (wave p)) = p := by
  simp [turn,cross_mulW,cross_wave]

theorem polar_norm (p : ℝ) (Y : W) :
    dot p Y ^ 2 + cross p Y ^ 2 = height Y ^ 2 - gram Y Y := by
  rw [gram_sq_eq_height_sub]
  have he : dot p Y ^ 2 + cross p Y ^ 2 = sine Y ^ 2 + cosine Y ^ 2 := by
    unfold dot cross
    linear_combination (sine Y ^ 2 + cosine Y ^ 2) * Real.sin_sq_add_cos_sq p
  rw [he,sine,cosine,div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

theorem polar_angle (hy : gram Y Y = 0) (hh : 0 < height Y) (hd : 0 < dot p Y) :
    sine Y = height Y * Real.sin (turn p Y) ∧ cosine Y = height Y * Real.cos (turn p Y) := by
  have he : √(1+(cross p Y / dot p Y)^2) = height Y / dot p Y := by
    have hu : 1 + (cross p Y / dot p Y)^2 = height Y ^ 2 / dot p Y ^ 2 := by
      have hn := polar_norm p Y
      rw [hy,sub_zero] at hn
      rw [div_pow]
      field_simp
      linarith only [hn]
    rw [hu, Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hh.le,Real.sqrt_sq hd.le]
  rw [turn,Real.sin_add,Real.cos_add,Real.sin_arctan,Real.cos_arctan,he]
  constructor
  · field_simp
    unfold dot cross
    linear_combination -sine Y * Real.sin_sq_add_cos_sq p
  · field_simp
    unfold dot cross
    linear_combination -cosine Y * Real.sin_sq_add_cos_sq p

theorem polar_repr (hy : gram Y Y = 0) (hh : 0 < height Y) (hd : 0 < dot p Y) :
    mulW (height Y) (wave (turn p Y)) = Y := by
  obtain ⟨hs,hc⟩ := polar_angle hy hh hd
  rw [sine] at hs
  rw [cosine,div_eq_iff (show √3 ≠ 0 by positivity)] at hc
  refine Eq.trans ?_ (show W.mk Y.m Y.u Y.v = Y from rfl)
  simp only [mulW,wave,ray,W.mk.injEq]
  exact ⟨by linarith only [hs,hc,m_eq_XZ Y],
    by linarith only [hs,hc,u_eq_XZ Y],by linarith only [hs,v_eq_hX Y]⟩

theorem polar_unit (hp : unit P) (hd : 0 < dot p P) : wave (turn p P) = P := by
  have h := polar_repr hp.2 (by rw [hp.1]; norm_num) hd
  simpa only [hp.1,mulW,one_mul] using h

end Bianchi32.Central.Final
