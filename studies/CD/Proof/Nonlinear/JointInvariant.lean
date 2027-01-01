module

public import Nonlinear.JointBase

/-! The two pulse invariants with their nonzero spatial errors. On the
positive branch the cubic identity recovers the first spatial derivative
of X/C, without a separate estimate of the derivative of N. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers

variable (f : Profile) (p : Domain)

def I₁ := (P₁ f p + N f p + 4) / C f p
def I₂ := (P₁ f p ^ 2 + S f p * N f p) / C f p ^ 3
def ratio := X f p / C f p
def defect := Y f p ^ 2 * (S f p + 4 * X f p + N f p) / C f p ^ 3

def errS := 2 * X f p * errX f p + 2 * Y f p * errY f p
def errP := errS f p + 2 * errX f p

def drift₁ := (errP f p + errN f p) / C f p

def drift₂ := (2 * P₁ f p * errP f p + errS f p * N f p + S f p * errN f p) / C f p ^ 3

/-- Equation (13), valid at all points. -/
theorem cubic :
    I₂ f p - I₁ f p * ratio f p ^ 2 - 2 * ratio f p ^ 3 = defect f p := by
  have hc := (C_pos f p).ne'
  unfold I₂ I₁ ratio defect P₁ S
  field_simp
  ring

variable {f p}

theorem Rates.ds (h : Rates f p) :
    TimeAt (S f) p (N f p * S f p - 2 * Y f p ^ 2 + errS f p) := by
  apply ((h.dx.pow 2).add (h.dy.pow 2)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, S, errS]
  ring

theorem Rates.dp (h : Rates f p) :
    TimeAt (P₁ f) p (N f p * (S f p + X f p) + errP f p) := by
  apply (h.ds.add (h.dx.const_mul 2)).congr_deriv
  unfold errP
  ring

theorem invariant₁ (hf : SolutionAt f p) : TimeAt (I₁ f) p (drift₁ f p) := by
  have h := rates hf
  have hc := (C_pos f p).ne'
  apply (((h.dp.add h.dn).add_const 4).div h.dc hc).congr_deriv
  simp only [drift₁, P₁, Pi.add_apply]
  field_simp
  ring

theorem invariant₂ (hf : SolutionAt f p) : TimeAt (I₂ f) p (drift₂ f p) := by
  have h := rates hf
  have hc := (C_pos f p).ne'
  apply (((h.dp.pow 2).add (h.ds.mul h.dn)).div (h.dc.pow 3) (pow_ne_zero 3 hc)).congr_deriv
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, drift₂, P₁, S, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

/-- The non-principal subsystem has exactly zero drift. -/
theorem zero_drift (hx : errX f p = 0) (hy : errY f p = 0) (hn : errN f p = 0) :
    drift₁ f p = 0 ∧ drift₂ f p = 0 := by
  simp [drift₁, drift₂, errP, errS, hx, hy, hn]

theorem ratio_space (hf : SolutionAt f p) (hc : SpaceAt (C f) p (spatial (C f) p)) :
    SpaceAt (ratio f) p (spatial (ratio f) p) :=
  ((rates hf).sx.div hc (C_pos f p).ne').differentiableAt.hasDerivAt

/-- The spatial derivative of the cubic needs no division by a small Y. -/
theorem cubic_space
    (hr : SpaceAt (ratio f) p (spatial (ratio f) p))
    (h₁ : SpaceAt (I₁ f) p (spatial (I₁ f) p))
    (h₂ : SpaceAt (I₂ f) p (spatial (I₂ f) p)) :
    2 * ratio f p * (I₁ f p + 3 * ratio f p) * spatial (ratio f) p =
      spatial (I₂ f) p - spatial (I₁ f) p * ratio f p ^ 2 - spatial (defect f) p := by
  have he : defect f = fun q => I₂ f q - I₁ f q * ratio f q ^ 2 - 2 * ratio f q ^ 3 :=
    funext fun q => (cubic f q).symm
  have hd := ((h₂.sub (h₁.mul (hr.pow 2))).sub ((hr.pow 3).const_mul 2)).deriv
  change spatial (fun q => I₂ f q - I₁ f q * ratio f q ^ 2 - 2 * ratio f q ^ 3) p = _ at hd
  rw [he, hd]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply]
  ring

theorem ratio_bounds (hx : 1 ≤ X f p) (hc : C f p ≤ 1) :
    1 ≤ ratio f p ∧ ratio f p ≤ I₁ f p := by
  have hp := C_pos f p
  refine ⟨(one_le_div hp).mpr (hc.trans hx), div_le_div_of_nonneg_right ?_ hp.le⟩
  unfold P₁ S
  linarith [N_pos f p, sq_nonneg (X f p), sq_nonneg (Y f p)]

/-- A uniform derivative estimate on X ≥ 1 and C ≤ 1. Its right hand
side has no spatial derivative of N outside the cubic invariants and the
small defect. -/
theorem ratio_space_bound (hx : 1 ≤ X f p) (hc : C f p ≤ 1)
    (hr : SpaceAt (ratio f) p (spatial (ratio f) p))
    (h₁ : SpaceAt (I₁ f) p (spatial (I₁ f) p))
    (h₂ : SpaceAt (I₂ f) p (spatial (I₂ f) p)) :
    |spatial (ratio f) p| ≤
      |spatial (I₂ f) p| + |spatial (I₁ f) p| + |spatial (defect f) p| := by
  obtain ⟨hr₁, hr₂⟩ := ratio_bounds hx hc
  have hsq : 1 ≤ ratio f p ^ 2 := one_le_pow₀ hr₁
  have hcoeff : ratio f p ^ 2 ≤ 2 * ratio f p * (I₁ f p + 3 * ratio f p) := by
    nlinarith only [sq_nonneg (ratio f p),
      mul_le_mul_of_nonneg_left hr₂ (show 0 ≤ ratio f p by linarith only [hr₁])]
  have hpos := (zero_lt_one.trans_le hsq).trans_le hcoeff
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, cubic_space hr h₁ h₂, abs_of_pos hpos]
  refine (abs_sub _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  rw [abs_mul, abs_pow, sq_abs, mul_add, mul_add]
  exact add_le_add (add_le_add
    (le_mul_of_one_le_left (abs_nonneg _) (hsq.trans hcoeff))
    ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))))
    (le_mul_of_one_le_left (abs_nonneg _) (hsq.trans hcoeff))

end Nonlinear.Joint
