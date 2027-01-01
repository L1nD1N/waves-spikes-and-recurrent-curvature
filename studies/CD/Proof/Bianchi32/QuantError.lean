module
public import Bianchi32.QuantCompare

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Control of the relative angular error, the support and both
transverse coefficients at one physical stop. -/

variable {p : Plan} {m e f : Jet} {A a b : ℝ} {n : ℕ}

theorem floor_pos (hj : p.T ≤ p.x^7*e.j) : 0 < e.j :=
  pos_of_mul_pos_right (p.T0.trans_le hj) (pow_nonneg p.x0.le _)

theorem normal_floor (hj : p.T ≤ p.x^7*e.j) (A : ℝ) :
    1 ≤ p.w^7*(e.normal p.T A).j := by
  rw [normal_j,mul_left_comm,inv_mul_eq_div,one_le_div p.T0]
  exact hj.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.x0.le p.le 7)
    (floor_pos hj).le)

theorem Pair.scale_back (ha : 0 < A) (hn : n+400 ≤ 2000)
    (h : Pair p n (A⁻¹*a) (A⁻¹*b)) :
    |b-a| ≤ p.eps*A := by
  have hh := h.lip.trans (p.pay hn)
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0 < A⁻¹),inv_mul_eq_div,
    div_le_iff₀ ha,abs_sub_comm a b] at hh
  exact hh

structure Comparison (p : Plan) (A : ℝ) (e m : Jet) : Prop where
  support : |e.j-m.j| ≤ p.w^500
  speed : |e.a-m.a| ≤ p.eps*A
  residual : e.b ≤ m.b + p.eps*A

theorem Approx.compare (h : Approx p A e m) (hm : Model p A m) (ha : 0 < A)
    (he : unit e.P) : Comparison p A e m := by
  have g := h.normal hm ha
  have h₀ := normal_floor hm.floor A
  have h₁ : unit (m.normal p.T A).P := hm.unit
  have h₂ : unit (e.normal p.T A).P := he
  constructor
  · have hh := g.support.lip.trans (p.pay (by decide : 17+400 ≤ 500))
    rw [normal_j,normal_j,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr p.T0),inv_mul_eq_div,
      div_le_div_iff_of_pos_right p.T0,abs_sub_comm m.j e.j] at hh
    exact hh
  · exact (g.angle h₁ h₂).scale_back ha (by decide)
  · have hu := g.neutral h₀
    have hv := g.contracted h₀ h₁ h₂
    rw [normal_u _ p.T0,normal_u _ p.T0] at hu
    rw [normal_v _ p.T0,normal_v _ p.T0] at hv
    apply max_le
    · exact (sub_le_iff_le_add'.mp (((le_abs_self _).trans (abs_abs_sub_abs_le _ _)).trans
        (hu.scale_back ha (by decide)))).trans (add_le_add_left (le_max_left _ _) _)
    · exact (sub_le_iff_le_add'.mp (((le_abs_self _).trans (abs_abs_sub_abs_le _ _)).trans
        (hv.scale_back ha (by decide)))).trans (add_le_add_left (le_max_right _ _) _)

theorem support_payment (hj : p.T ≤ p.x^7*e.j) : p.w^500 ≤ p.eps*e.j := by
  rw [Plan.eps,div_mul_eq_mul_div,le_div_iff₀ p.T0]
  have hw := (pow_le_pow_left₀ p.x0.le p.le 7)
  calc
    _ ≤ p.w^500*(p.w^7*e.j) := mul_le_mul_of_nonneg_left
      (hj.trans (mul_le_mul_of_nonneg_right hw (floor_pos hj).le)) (pow_nonneg p.w0.le _)
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (prod p.w1 (by decide)) (floor_pos hj).le

structure Move (p : Plan) (e f : Jet) : Prop where
  gain : ∃ d : ℝ, 1 ≤ d ∧ |f.j-d*e.j| ≤ p.eps*e.j ∧
    |(|f.a| - d*|e.a|)| ≤ p.eps*|e.a|
  residual : f.b ≤ e.b + p.eps*|e.a|

theorem Comparison.move (h : Comparison p |e.a| f m) (hj : p.T ≤ p.x^7*e.j)
    (d : ℝ) (hd : 1 ≤ d) (hj' : m.j = d*e.j) (ha : |m.a| = d*|e.a|) (hb : m.b ≤ e.b) :
    Move p e f := by
  refine ⟨⟨d,hd,?_,?_⟩,h.residual.trans (add_le_add_left hb _)⟩
  · rw [←hj']; exact h.support.trans (support_payment hj)
  · rw [←ha]; exact (abs_abs_sub_abs_le _ _).trans h.speed

end Bianchi32.Quant

