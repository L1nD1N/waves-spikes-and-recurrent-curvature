module
public import BianchiAttractor.Barrier

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! Uniform bounds for both branches and the quadratic error at the wave arcs. -/

variable {q : State}

lemma p_bound (hs : q ∈ space) : |P q| ≤ 2 := by
  rw [abs_le]
  apply abs_le_of_sq_le_sq' _ (by norm_num)
  nlinarith only [defect hs, sq_nonneg (D q - 2), sq_nonneg (M q), sq_nonneg (q 2)]

lemma p_sq (hs : q ∈ space) : P q^2 ≤ 3*D q := by
  nlinarith only [defect hs, sq_nonneg (D q), sq_nonneg (M q), sq_nonneg (q 2)]

lemma m_sq (hs : q ∈ space) : M q^2 ≤ D q - q 2^2 := by
  nlinarith only [defect hs, sq_nonneg (D q), sq_nonneg (P q)]

lemma r_sq (hs : q ∈ space) : q 2^2 ≤ D q := by
  nlinarith only [m_sq hs,sq_nonneg (M q)]

lemma l_sq (hs : q ∈ space) (ha : 0 ≤ q 5) : L q^2 ≤ M q^2 + 4*q 5 := by
  nlinarith only [circle hs,mul_le_mul_of_nonneg_right (abs_le.mp (coord q hs 0)).1 ha]

lemma mix_le (hs : q ∈ space) (ha : 0 ≤ q 5) :
    |mix q| ≤ D q - q 2^2 + 2*q 5 := by
  unfold mix
  rw [abs_le]
  constructor <;> nlinarith only [l_sq hs ha, m_sq hs,
    sq_nonneg (M q + L q),sq_nonneg (M q - L q)]

lemma mix_sq (hs : q ∈ space) (ha : 0 ≤ q 5) :
    mix q ^ 2 ≤ D q^2 + 4*q 5*D q := by
  have hm : M q^2 ≤ D q := by nlinarith only [m_sq hs,sq_nonneg (q 2)]
  unfold mix
  rw [mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (L q)),
    mul_le_mul_of_nonneg_right (l_sq hs ha) (Dpos hs),
    mul_le_mul_of_nonneg_right hm (Dpos hs)]

lemma combo_le (hs : q ∈ space) (ha : 0 ≤ q 5) :
    |combo q| ≤ 6*(D q - q 2^2) + 14*q 5 := by
  unfold combo
  have hb := abs_add_le (6*mix q) (q 5*P q)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_pos (by norm_num : (0:ℝ)<6)] at hb
  linarith only [hb,mix_le hs ha,mul_le_mul_of_nonneg_left (p_bound hs) ha]

structure Small (q : State) : Prop where
  mem : q ∈ space
  pos : 0 < q 5
  tiny : q 5 ≤ 1 / 100000000000000000000

namespace Small
variable (h : Small q)
include h

lemma unit : q 5 ≤ 1 := by linarith [h.tiny]
lemma divisor : 20 ≤ denom q := by unfold denom; linarith [h.tiny]

lemma coeff_le : |coeff q| ≤ 1 := by
  have hh : 0 < denom q := by linarith [h.divisor]
  rw [coeff,abs_div,abs_of_pos hh,div_le_iff₀ hh]
  norm_num
  linarith [h.divisor]

lemma slope_le : |slopeC q| ≤ 1 := by
  have hh : 0 < denom q := by linarith [h.divisor]
  rw [slopeC,abs_div,abs_of_pos (sq_pos_of_pos hh),div_le_iff₀ (sq_pos_of_pos hh)]
  norm_num
  nlinarith [h.divisor]

lemma branches :
    D q - 200014*q 5 ≤ inner q - outer q ∧
    inner q - outer q ≤ 10006*D q - 199986*q 5 := by
  have hw : |coeff q * combo q| ≤ 6*(D q - q 2^2) + 14*q 5 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h.coeff_le).trans (combo_le h.mem h.pos.le)
  obtain ⟨hl,hu⟩ := abs_le.mp hw
  unfold inner
  constructor <;> linarith only [hl,hu,r_sq h.mem,sq_nonneg (q 2)]

lemma aP : (q 5*P q)^2 ≤ 3*q 5*D q := by
  rw [mul_pow]
  have ha := h.pos
  have h2 : q 5^2 ≤ q 5 := by nlinarith [h.unit]
  nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (P q)),
    mul_le_mul_of_nonneg_left (p_sq h.mem) ha.le]

lemma E_sq : E q^2 ≤ 10*D q^2 + 28*q 5*D q := by
  have hm := m_sq h.mem
  have h4 : M q^2 ≤ D q := by nlinarith only [hm,sq_nonneg (q 2)]
  have hw : (M q^2)^2 ≤ D q^2 := pow_le_pow_left₀ (sq_nonneg _) h4 2
  have hu : (q 5 * D q / 2)^2 ≤ D q^2 / 4 := by
    rw [div_pow,mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right
      (show q 5^2 ≤ 1 by nlinarith [h.pos,h.unit]) (sq_nonneg (D q))]
  have e : E q = -(q 5*P q) - (q 5*D q/2) - mix q + M q^2 := by
    rw [reducedE h.mem,mix]; ring
  rw [e]
  nlinarith only [h.aP,hu,mix_sq h.mem h.pos.le,hw,sq_nonneg (D q),
    sq_nonneg (q 5*P q - q 5*D q/2),sq_nonneg (mix q + M q^2),
    sq_nonneg (q 5*P q + q 5*D q/2 - mix q + M q^2)]

lemma product_bound :
    |q 5 * rate q * combo q| ≤ 50*D q^2 + 175*q 5*D q := by
  have hf : rate q^2 ≤ 22*D q^2 + 56*q 5*D q := by
    unfold rate
    nlinarith only [h.E_sq,sq_nonneg (E q + D q)]
  have hw : combo q^2 ≤ 72*D q^2 + 294*q 5*D q := by
    unfold combo
    nlinarith only [mix_sq h.mem h.pos.le,h.aP,sq_nonneg (6*mix q-q 5*P q)]
  rw [mul_assoc,abs_mul,abs_of_pos h.pos]
  apply (mul_le_of_le_one_left (abs_nonneg _) h.unit).trans
  rw [abs_le]
  constructor <;> nlinarith only [hf,hw,sq_nonneg (D q),sq_nonneg (rate q + combo q),
    sq_nonneg (rate q - combo q)]

end Small
end BianchiAttractor

