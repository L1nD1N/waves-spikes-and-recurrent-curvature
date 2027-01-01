module

public import Nonlinear.LayerBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two twist roots are calculated from the actual instantaneous
radius and twist magnitude. The separation is proved at every interior
point. Their motion is proportional to the error in the invariant. -/

@[expose] public section
noncomputable section
namespace Nonlinear.Layer

namespace Point
variable (p : Point)

def gap := Real.sqrt (p.H^2 - 16)
def m := (p.H - p.gap) / 2
def M := (p.H + p.gap) / 2
def ratio := p.m / p.M
def dm := -p.m * p.drift / p.gap
def dM := p.M * p.drift / p.gap
def dRatio := -2 * p.ratio * p.drift / p.gap

theorem sum_roots : p.m + p.M = p.H := by unfold m M; ring
theorem sub_roots : p.M - p.m = p.gap := by unfold m M; ring

namespace Interior
variable {p} (h : p.Interior)
include h

theorem high : 4 < p.H := by
  have hr := h.radius
  rw [Point.H]
  apply (mul_lt_mul_iff_left₀ hr).mp
  rw [add_mul, div_mul_cancel₀ _ hr.ne']
  nlinarith [h.twist, sq_nonneg (p.R - 2)]

theorem disc : 0 < p.H^2 - 16 := by nlinarith [h.high]
theorem gap_pos : 0 < p.gap := Real.sqrt_pos.mpr h.disc
theorem ordered : p.m < p.M := sub_pos.mp (p.sub_roots ▸ h.gap_pos : 0 < p.M - p.m)

theorem product : p.m * p.M = 4 := by
  have g : p.gap^2 = p.H^2 - 16 := Real.sq_sqrt h.disc.le
  unfold m M
  linear_combination -g / 4

theorem M_pos : 0 < p.M := by
  unfold M
  linarith [h.high, h.gap_pos]

theorem m_pos : 0 < p.m := by
  apply (mul_lt_mul_iff_left₀ h.M_pos).mp
  rw [zero_mul, h.product]
  norm_num

/-- The outgoing root is the reflection of the incoming root. -/
theorem reflection : p.M = 4 / p.m :=
  (eq_div_iff h.m_pos.ne').mpr ((mul_comm _ _).trans h.product)

theorem subcritical : p.m < 2 := by
  have hh : 0 < p.m * (p.M - p.m) := mul_pos h.m_pos (sub_pos.mpr h.ordered)
  nlinarith [h.product]

theorem supercritical : 2 < p.M := by
  have hh : 0 < p.M * (p.M - p.m) := mul_pos h.M_pos (sub_pos.mpr h.ordered)
  nlinarith [h.product, h.M_pos]

theorem factor : p.N = (p.R - p.m) * (p.M - p.R) := by
  have he : (p.m + p.M) * p.R = p.R^2 + 4 + p.N := by
    rw [p.sum_roots, Point.H, add_mul, div_mul_cancel₀ _ h.radius.ne']
    ring
  linear_combination -he + h.product

theorem lower : p.m < p.R := by
  by_contra! hle
  have hn := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle)
    (sub_nonneg.mpr (hle.trans h.ordered.le))
  exact h.twist.not_ge (h.factor.symm ▸ hn)

theorem upper : p.R < p.M := by
  by_contra! hle
  have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.lower.le)
    (sub_nonpos.mpr hle)
  exact h.twist.not_ge (h.factor.symm ▸ hn)

/-- The twist deficit is an exact square, with the instantaneous
maximum at the arithmetic midpoint. -/
theorem deficit : p.gap^2 / 4 - p.N = (p.R - (p.m + p.M) / 2)^2 := by
  rw [← p.sub_roots, h.factor]
  ring

end Interior
end Point

namespace Jet

variable {p : ℝ → Point} {t : ℝ} (j : Jet p t) (h : (p t).Interior)
include j h

theorem gap :
    HasDerivAt (fun s => (p s).gap) ((p t).H * (p t).drift / (p t).gap) t := by
  apply ((((j.invariant h.radius).pow 2).sub_const 16).sqrt h.disc.ne').congr_deriv
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  rw [Point.gap]
  ring

theorem lower_root : HasDerivAt (fun s => (p s).m) (p t).dm t := by
  apply (((j.invariant h.radius).fun_sub (j.gap h)).div_const 2).congr_deriv
  have hg := h.gap_pos
  generalize p t = q at *
  rw [Point.dm, Point.m]
  field_simp
  ring

theorem upper_root : HasDerivAt (fun s => (p s).M) (p t).dM t := by
  apply (((j.invariant h.radius).fun_add (j.gap h)).div_const 2).congr_deriv
  have hg := h.gap_pos
  generalize p t = q at *
  rw [Point.dM, Point.M]
  field_simp
  ring

theorem root_ratio : HasDerivAt (fun s => (p s).ratio) (p t).dRatio t := by
  apply ((j.lower_root h).fun_div (j.upper_root h) h.M_pos.ne').congr_deriv
  have hg := h.gap_pos
  have hM := h.M_pos
  generalize p t = q at *
  simp only [Point.dm, Point.dM, Point.dRatio, Point.ratio]
  field_simp
  ring

end Jet
end Nonlinear.Layer
