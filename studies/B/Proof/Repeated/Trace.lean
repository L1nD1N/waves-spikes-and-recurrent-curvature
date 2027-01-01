module
public import Repeated.Base
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace Repeated
open Transition.Tilt

/-! The spatial phase cancels the scalar diagonal of the principal part.
    The remaining rank-one term can be contracted before using the constraint. -/

private theorem trace_linear (a : Base ℂ) (w : ℂ) (hh : a.h = 1) :
    (∑ i : Fin 4,
      ((unmix a.e ((w*a.c) • J (Pi.single i (1 : ℂ)))) i +
      (unmix a.e (Fu a.U a.N (Pi.single i 1))) i +
      (w*a.e^2/(1-a.e^2)) * ((Pi.single i (1 : ℂ) : Vec ℂ) i))) =
      (2*a.N-2)/(1-a.e^2) := by
  simp [Fin.sum_univ_four, unmix, mix, J, Fu, Pi.single_apply, Base.e, hh]
  ring

private theorem trace_rank (a : Base ℂ) (w : ℂ) (y : Vec ℂ) :
    (∑ i : Fin 4, a.N*a.read w (Pi.single i 1) * y i) = a.N*a.read w y := by
  simp [Fin.sum_univ_four, Base.read, dot, J, mix, Pi.single_apply]
  ring

private theorem read_correction (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (hc : a.c ≠ 0) (he : 1 - a.e^2 ≠ 0)
    (hD : w + a.lam ≠ 0) (hE : w - a.N/2 ≠ 0) (hcon : a.constraint = 0) :
    a.N * a.read w (unmix a.e a.U - (a.h/a.denom w) • a.B) =
      -(a.N*a.M/(w-a.N/2)) - a.N*a.M/(w+a.lam) := by
  have hu : dot a.U (J a.U) = 4*a.e*a.M := by
    unfold Base.constraint at hcon
    linear_combination 4 * hcon
  have htilt : a.e = a.c := by rw [Base.e, hh, one_mul]
  have hcoeff : a.coeff w = a.c*(w-a.N/2) := by
    rw [Base.coeff, htilt]
    ring
  rw [Base.read, mix_sub, mix_unmix _ _ he, mix_smul, a.mix_B he, J_sub, J_smul,
    dot_sub, dot_smul, flux, hu, htilt, hcoeff, Base.denom, hh, one_mul]
  generalize hω : w-a.N/2 = E at hE ⊢
  field_simp
  rw [← hω]
  unfold Base.lam
  ring

/-- The trace in the fixed group phase, with the spatial scale chosen so h = 1. -/
theorem generator_trace (a : Base ℂ) (w : ℂ) (hh : a.h = 1)
    (hc : a.c ≠ 0) (he : 1 - a.e^2 ≠ 0)
    (hD : w + a.lam ≠ 0) (hE : w - a.N/2 ≠ 0) (hcon : a.constraint = 0) :
    (generator a w).trace = (2*a.N-2)/(1-a.e^2) -
      a.N*a.M/(w-a.N/2) - a.N*a.M/(w+a.lam) := by
  have h : ∀ x y z : ℂ, x - y - z = x + (-y-z) := by intros; abel
  rw [h, ← read_correction a w hh hc he hD hE hcon,
    ← trace_rank, ← trace_linear a w hh, ← Finset.sum_add_distrib]
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, generator, Matrix.of_apply, Base.reduced, Base.lower,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  abel

/-- The basis-response matrix acts on every input by the reduced equation
and the spatial phase derivative. -/
theorem generator_action (a : Base ℂ) (w : ℂ) (hh : a.h = 1) (f : Wave) :
    (generator a w).mulVec f = a.reduced w f + (w*a.shiftRate) • f := by
  have hFu (x y : Wave) : Fu a.U a.N (x+y) = Fu a.U a.N x + Fu a.U a.N y := by
    have H := Fu_sub a.U a.N (x+y) y
    rw [add_sub_cancel_right] at H
    exact (sub_eq_iff_eq_add.mp H.symm)
  let G : Wave →ₗ[ℂ] Wave := {
    toFun := fun x => a.reduced w x + (w*a.shiftRate) • x
    map_add' := by
      intro x y
      simp only [Base.reduced, Base.lower, Base.read, J_add, mix_add, dot_add,
        smul_add, unmix_add, hFu, neg_add, add_div, mul_add, add_smul]
      abel
    map_smul' := by
      intro r x
      simp only [RingHom.id_apply, Base.reduced, J_smul, unmix_smul, a.lower_smul, smul_add]
      rw [smul_comm (w*a.shiftRate) r, smul_comm (w*a.c) r] }
  have hv : (∑ j, f j • (Pi.single j (1 : ℂ) : Wave)) = f := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hs : w*a.shiftRate = w*a.e^2/(1-a.e^2) := by
    rw [Base.shiftRate, Base.e, hh]
    ring
  change _ = G f
  conv_rhs => rw [← hv, map_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, generator, Matrix.of_apply, Finset.sum_apply,
    map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [G, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs]
  rw [mul_comm]

end Repeated
