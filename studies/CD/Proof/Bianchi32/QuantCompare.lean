module
public import Bianchi32.QuantNormalize

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Uniform perturbation estimate for the coframe. No lower bound is
initially imposed on the support of the perturbed point. -/

variable {p : Plan} {m e : Jet} {A : ℝ} {n : ℕ}

theorem Plan.pay (p : Plan) {n k : ℕ} (h : n+400 ≤ k) :
    p.w^n*p.err ≤ p.w^k/p.T := by
  rw [Plan.err,←mul_div_assoc,←pow_add]
  exact div_le_div_of_nonneg_right (power p.w1 h) p.T0.le

theorem Plan.coarse (p : Plan) {n k : ℕ} (h : n+400+k ≤ 10000) :
    p.w^k*(p.w^n*p.err) ≤ 1 := by
  rw [Plan.err,←mul_div_assoc,←mul_div_assoc,←pow_add,←pow_add]
  exact (div_le_one p.T0).mpr (p.wp (by omega))

theorem recover_speed (h : unit e.P) : -gram e.V (rot e.P)/3 = e.a := by
  rw [Jet.V,gram_mulW_left,gram_rot_unit _ h]
  ring

namespace Matched
variable (h : Matched p m e)
include h

theorem support : Pair p 17 m.j e.j := by
  have hw := h.pos.gram_pair h.dir
  exact hw

theorem angle (hm : unit m.P) (he : unit e.P) : Pair p 18 m.a e.a := by
  rw [←recover_speed hm,←recover_speed he]
  exact (h.ang.gram_pair h.dir.rot_pair).neg.div (by norm_num : (1:ℝ) ≤ 3)

theorem reserve (hm : 1 ≤ p.w^7*m.j) :
    1 ≤ p.w^8*m.j ∧ 1 ≤ p.w^8*e.j := by
  have hp := p.w2
  have hh : 2 ≤ p.w^8*m.j := by
    rw [pow_succ p.w 7,mul_comm (p.w^7),mul_assoc]
    exact hp.trans (le_mul_of_one_le_right p.w0.le hm)
  have he := mul_le_mul_of_nonneg_left (le_abs_self (m.j-e.j)) (pow_nonneg p.w0.le 8)
  have hv := (mul_le_mul_of_nonneg_left h.support.lip
    (pow_nonneg p.w0.le 8)).trans (p.coarse (by decide))
  exact ⟨by linarith only [hh],by linarith only [hh,he,hv]⟩

theorem reciprocal (hm : 1 ≤ p.w^7*m.j) : Pair p 33 m.j⁻¹ e.j⁻¹ :=
  h.support.inv (h.reserve hm).1 (h.reserve hm).2

theorem neutral (hm : 1 ≤ p.w^7*m.j) : Pair p 149 m.u e.u := by
  simp only [Jet.u,eta,div_eq_mul_inv]
  exact (h.vec.gram_pair h.dir).mul (h.reciprocal hm)

theorem center (hm : 1 ≤ p.w^7*m.j) :
    Pair p 52 (back m.Y m.P) (back e.Y e.P) := by
  have he (Y P : W) : back Y P = gram Y Y / 2 * (J Y P)⁻¹ := by
    simp only [back,div_eq_mul_inv,mul_inv,mul_assoc]
  rw [he,he]
  exact ((h.pos.gram_pair h.pos).div (by norm_num : (1:ℝ) ≤ 2)).mul (h.reciprocal hm)

theorem transverse (hm : 1 ≤ p.w^7*m.j) :
    Pair p 170 (transv m.Y m.P m.U) (transv e.Y e.P e.U) :=
  (((h.neutral hm).mul (h.pos.gram_pair h.dir.rot_pair)).sub
    (h.vec.gram_pair h.dir.rot_pair)).div (by norm_num : (1:ℝ) ≤ 3)

theorem contracted (hm : 1 ≤ p.w^7*m.j) (hu : unit m.P) (hv : unit e.P) :
    Pair p 205 m.v e.v := by
  simp only [Jet.v,beta,div_eq_mul_inv]
  exact ((h.transverse hm).sub ((h.center hm).mul (h.angle hu hv))).mul (h.reciprocal hm)

end Matched

def Plan.eps (p : Plan) := p.w^2000 / p.T

theorem Plan.eps_pos (p : Plan) : 0 < p.eps := div_pos (pow_pos p.w0 _) p.T0

theorem Plan.eps_small (p : Plan) : p.eps ≤ 1/1000 := by
  rw [Plan.eps,div_le_div_iff₀ p.T0 (by norm_num),one_mul,mul_comm]
  exact (mul_le p.w1 (by linarith only [p.big]) (by decide : 2000+1 ≤ 10000)).trans p.long

end Bianchi32.Quant

