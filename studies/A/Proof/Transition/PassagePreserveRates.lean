module
public import Transition.PassagePreserveBase

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt

/-! Exact algebraic propagation laws for the two defects of a general
augmented vector. We compute off the admissible subspace, where replacing
the oscillatory terms by the constraints introduces a defect correction. -/

variable (a : Base ℂ) (ω : ℂ) (x : Aug ℂ)

/-- Variations due to the unscaled background flow alone. -/
def balanceDrift :=
  (a.lam * a.coeff ω - a.e * a.N * a.M) * x.2.1 +
  (dot a.B (J (mix a.e x.1)) + a.e * a.lam * dot a.U x.1) / 2

def primitiveDrift :=
  ω * a.c * a.lam * x.2.2 - a.e * a.lam * x.1 0

private theorem lin_split (dm : Mode ℂ) :
    a.linDot ω (x.1, x.2.1, 0) dm = balanceDrift a ω x + a.lin ω dm := by
  simp only [Base.linDot, balanceDrift, Base.lin]
  ring

private theorem aug_motion (hd : a.denom ω ≠ 0) :
    ((a.augRate ω x).1, (a.augRate ω x).2.1, (0 : ℂ)) =
      a.rhs ω (x.1, x.2.1, 0) - (a.N * x.2.1 / a.denom ω) • a.line ω := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Base.augRate, Base.fRate, Base.rhs, Base.forcing, Base.line,
      Prod.fst_sub, Prod.smul_fst, mul_zero, zero_smul, sub_zero]
  · simp only [Base.augRate, Base.bRate, Base.rhs, Base.line, Prod.fst_sub,
      Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · simp [Base.rhs, Base.line, hd]

theorem balance_augRate (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hC : a.constraint = 0) :
    balanceDrift a ω x + a.balance ω (a.augRate ω x).1 (a.augRate ω x).2.1 =
      (a.N - 1) * a.balance ω x.1 x.2.1 := by
  rw [Base.balance, aug_motion a ω x hd, a.lin_sub, a.lin_smul, a.lin_line ω he,
    hC, mul_zero, mul_zero, sub_zero, ← lin_split]
  exact a.propagate ω he hC _

theorem primitive_augRate (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hw : ω ≠ 0) :
    primitiveDrift a ω x + a.primitive ω (a.augRate ω x).1 (a.augRate ω x).2.2 =
      a.lam * a.primitive ω x.1 x.2.2 := by
  have H := a.primitiveDot_rate ω he hd hc hw x.1 x.2.1
  rw [Base.primitiveDot, div_eq_iff (mul_ne_zero hw hc)] at H
  simp only [primitiveDrift, Base.primitive, Base.augRate]
  linear_combination -H

def defects : Aug ℂ := (0, a.balance ω x.1 x.2.1, a.primitive ω x.1 x.2.2)

def tiltFactor (a : Base ℂ) := a.e / (1 - a.e^2)

def corrected :=
  a.augRate ω x + (ω * a.shiftRate) • x - tiltFactor a • defects a ω x

private theorem corrected_shape (hc : a.c ≠ 0) (hz : a.U 2 + a.e * (a.U 0 + 4) = 0) :
    corrected a ω x =
      ((ω * a.c / (1 - a.e^2)) • J x.1, 0, 0) + a.augLower (a.h / a.denom ω) x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [corrected, defects, Base.augRate, Base.fRate, Base.augLower, Prod.fst_sub,
      Prod.fst_add, Prod.smul_fst, smul_zero, sub_zero, unmix_add]
    rw [← a.principal]
    funext i
    simp only [unmix_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [corrected, defects, Base.augRate, Base.bRate, Base.augLower, Prod.snd_sub,
      Prod.fst_sub, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Base.balance, Base.lin, mul_zero, sub_zero, Base.coeff, mix, J_add, J_smul, J_J,
      dot_add, dot_smul, tiltFactor, Base.shiftRate]
    rw [dot_comm (J a.U + a.e • a.U) x.1, dot_add, dot_smul, dot_comm x.1 a.U,
      dot_comm x.1 (J a.U), dot_J]
    ring
  · simp only [corrected, defects, Base.augRate, Base.primitiveRate, Base.augLower,
      Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Base.primitive,
      tiltFactor, Base.shiftRate]
    rw [eq_neg_of_add_eq_zero_left hz]
    have H : a.N * x.2.1 * (-(a.e * (a.U 0 + 4))) / (a.c * a.denom ω) =
        -(a.N * x.2.1 * (a.h / a.denom ω) * (a.U 0 + 4)) := by
      unfold Base.e
      rw [div_mul_eq_div_div]
      field_simp
    rw [H]
    ring

theorem augMatched_corrected (R : ℂ) (he : 1 - a.e^2 ≠ 0) (hc : a.c ≠ 0) (hR : R ≠ 0)
    (hz : a.U 2 + a.e * (a.U 0 + 4) = 0) :
    a.augMatched ω R x = (a.logRate R)⁻¹ • corrected a ω x := by
  rw [corrected_shape a ω x hc hz, smul_add, Base.augMatched]
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    simp only [Base.logRate, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    field_simp
  · simp
  · simp

/-- The extra contribution to the balance rate is real for a real background.
The phase has completely canceled from the equation for the primitive. -/
def balanceRate (a : Base ℂ) := a.N - 1 + tiltFactor a * a.e * a.N / 2

private theorem balance_corrected (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hC : a.constraint = 0) :
    balanceDrift a ω x + a.balance ω (corrected a ω x).1 (corrected a ω x).2.1 =
      balanceRate a * a.balance ω x.1 x.2.1 := by
  have H := balance_augRate a ω x he hd hC
  simp only [corrected, defects, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero, smul_eq_mul, Base.balance,
    Base.lin, mul_zero, mix_add, mix_smul, J_add, J_smul, dot_add, dot_smul,
    balanceRate, tiltFactor, Base.coeff, Base.shiftRate] at H ⊢
  linear_combination H

private theorem primitive_corrected (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hw : ω ≠ 0) :
    primitiveDrift a ω x + a.primitive ω (corrected a ω x).1 (corrected a ω x).2.2 =
      a.lam * a.primitive ω x.1 x.2.2 := by
  have H := primitive_augRate a ω x he hd hc hw
  simp only [corrected, defects, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_zero, sub_zero, smul_eq_mul, Base.primitive,
    Pi.add_apply, Pi.smul_apply, tiltFactor, Base.shiftRate] at H ⊢
  linear_combination H

theorem balance_matched (R : ℂ) (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hR : R ≠ 0) (hC : a.constraint = 0)
    (hz : a.U 2 + a.e * (a.U 0 + 4) = 0) :
    (a.logRate R)⁻¹ * balanceDrift a ω x +
      a.balance ω (a.augMatched ω R x).1 (a.augMatched ω R x).2.1 =
      (a.logRate R)⁻¹ * balanceRate a * a.balance ω x.1 x.2.1 := by
  rw [augMatched_corrected a ω x R he hc hR hz, mul_assoc _ (balanceRate a),
    ← balance_corrected a ω x he hd hC, mul_add]
  simp only [Prod.smul_fst, Prod.smul_snd, Base.balance, Base.lin, mix_smul,
    J_smul, dot_smul, smul_eq_mul]
  ring

theorem primitive_matched (R : ℂ) (he : 1 - a.e^2 ≠ 0) (hd : a.denom ω ≠ 0)
    (hc : a.c ≠ 0) (hR : R ≠ 0) (hw : ω ≠ 0)
    (hz : a.U 2 + a.e * (a.U 0 + 4) = 0) :
    (a.logRate R)⁻¹ * primitiveDrift a ω x +
      a.primitive ω (a.augMatched ω R x).1 (a.augMatched ω R x).2.2 =
      (a.logRate R)⁻¹ * a.lam * a.primitive ω x.1 x.2.2 := by
  rw [augMatched_corrected a ω x R he hc hR hz, mul_assoc _ a.lam,
    ← primitive_corrected a ω x he hd hc hw, mul_add]
  simp only [Prod.smul_fst, Prod.smul_snd, Base.primitive, Pi.smul_apply, smul_eq_mul]
  ring

end Transition.Passage
