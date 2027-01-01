module
public import Transition.PassageBase

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt

/-! Reconstruction on the admissible subspace. Neither chart pivot is
needed for uniqueness of the two primitives at nonzero frequency. -/

variable {a : Base ℝ} {κ : ℝ} {v : Uniform.Space} {x : Aug ℂ}

theorem augment_lift (hk : κ ≠ 0) (hc : a.c ≠ 0)
    (hx : a.toComplex.Admissible (freq κ) x) :
    a.toComplex.augment (freq κ) (a.toComplex.lift (freq κ) x.1) = x := by
  let b := a.toComplex
  let ω := freq κ
  have hn := a.coeff_ne κ hk hc
  have hp := mul_ne_zero (show ω ≠ 0 from
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero)
    (show b.c ≠ 0 from Complex.ofReal_ne_zero.mpr hc)
  have hb : b.read ω x.1 = x.2.1 := by
    have H := hx.1
    simp only [Base.balance, Base.lin, mul_zero, sub_zero] at H
    rw [Base.read, div_eq_iff (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn)]
    linear_combination -2 * H
  have hq : (x.1 2 + b.e * x.1 0) / (ω*b.c) = x.2.2 := by
    rw [div_eq_iff hp, mul_comm x.2.2]
    exact (sub_eq_zero.mp hx.2).symm
  change b.augment ω (b.lift ω x.1) = x
  rw [Base.augment, b.f_lift, hq]
  simp [Base.b, Base.lift, hb]

theorem retrieve_eq (hi : Bool) (hk : κ ≠ 0) (hc : a.c ≠ 0)
    (hv : a.toComplex.Admissible (freq κ) (Uniform.pack.symm v)) :
    retrieve hi a κ v = Uniform.pack.symm v := by
  cases hi
  · rfl
  · exact augment_lift hk hc hv

theorem retrieve_pack (hi : Bool) (hk : κ ≠ 0) (hc : a.c ≠ 0)
    (hx : a.toComplex.Admissible (freq κ) x) :
    retrieve hi a κ (Uniform.pack x) = x := by
  rw [retrieve_eq hi hk hc, Uniform.pack.symm_apply_apply]
  rwa [Uniform.pack.symm_apply_apply]

theorem enter_admissible (m κ : ℝ) (a : Base ℝ) (b : Frame) (u : Coeff)
    (hv : a.toComplex.pivot ≠ 0) :
    a.toComplex.Admissible (freq κ) (Uniform.pack.symm (enter m κ a b u)) := by
  rw [enter, Uniform.pack.symm_apply_apply]
  exact a.toComplex.fromCoords_admissible _ hv _

end Transition.Passage
