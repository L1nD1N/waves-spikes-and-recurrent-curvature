module
public import BianchiAttractor.Bounds

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The derivative may be large near the plane waves. Cancelling its linear
part leaves an error dominated by the defect multiplier. -/

variable {q : State}

namespace Small

variable (h : Small q)
include h

lemma residual_bound :
    |remW q| ≤ P q^2/2 + 400*D q^2 + 300*q 5*D q := by
  have hd := Dpos h.mem
  have hm : M q^2 ≤ D q := by nlinarith only [m_sq h.mem,sq_nonneg (q 2)]
  have he : |6*E q*mix q| ≤ 33*D q^2 + 96*q 5*D q := by
    rw [abs_le]
    constructor <;> nlinarith only [h.E_sq,mix_sq h.mem h.pos.le,
      sq_nonneg (E q + mix q),sq_nonneg (E q - mix q)]
  have hep : |q 5*E q*P q| ≤ 5*D q^2 + 16*q 5*D q := by
    rw [abs_le]
    constructor <;> nlinarith only [h.E_sq,h.aP,mul_nonneg h.pos.le hd,
      sq_nonneg (E q + q 5*P q),sq_nonneg (E q - q 5*P q)]
  have hn : |2*M q^2 - q 5*D q| ≤ 2*D q := by
    rw [abs_le]
    constructor <;> nlinarith only [hm,hd,mul_nonneg h.pos.le hd,sq_nonneg (M q),
      mul_le_of_le_one_left hd h.unit]
  have hy : |12*P q*(2*M q^2-q 5*D q)| ≤ P q^2/2 + 288*D q^2 := by
    have hu := sq_le_sq.mpr (hn.trans (le_abs_self _))
    rw [abs_le]
    constructor <;> nlinarith only [hu,sq_nonneg (P q+12*(2*M q^2-q 5*D q)),
      sq_nonneg (P q-12*(2*M q^2-q 5*D q))]
  have hl : D q*(L q^2+M q^2) ≤ 2*D q^2+4*q 5*D q := by
    nlinarith only [mul_le_mul_of_nonneg_left (l_sq h.mem h.pos.le) hd,
      mul_le_mul_of_nonneg_left hm hd]
  have h2 : q 5^2 ≤ q 5 := by nlinarith [h.unit,h.pos]
  unfold remW
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp he, abs_le.mp hep,abs_le.mp hy,
    mul_le_mul_of_nonneg_left (p_sq h.mem) h.pos.le,
    mul_nonneg h.pos.le (sq_nonneg (P q)),hl,
    mul_nonneg hd (add_nonneg (sq_nonneg (L q)) (sq_nonneg (M q))),
    mul_le_mul_of_nonneg_left hm h.pos.le,mul_nonneg h.pos.le (sq_nonneg (M q)),
    mul_le_mul_of_nonneg_right h2 hd,mul_nonneg (sq_nonneg (q 5)) hd,
    mul_le_mul_of_nonneg_left (r_sq h.mem) h.pos.le,mul_nonneg h.pos.le (sq_nonneg (q 2)),
    sq_nonneg (D q),mul_nonneg h.pos.le hd]

lemma error_bound :
    coeff q*remW q - slopeC q*q 5*rate q*combo q ≤
      P q^2/2 + 450*D q^2 + 475*q 5*D q := by
  have h1 : coeff q*remW q ≤ |remW q| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h.coeff_le
  have h2 : -(slopeC q*(q 5*rate q*combo q)) ≤ |q 5*rate q*combo q| := by
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h.slope_le
  linarith only [h1,h2,h.residual_bound,h.product_bound]

lemma inner_rate (hi : inner q ≤ outer q) :
    6 - 1/10000 ≤ rate q - 2*K q := by
  have hd : D q ≤ 1/100000000000 := by linarith only [h.branches.1,h.tiny,hi]
  have hp : -(1/100000) ≤ P q := by nlinarith only [p_sq h.mem,hd]
  have hr : radial q ≤ D q + q 5 := by
    have hg := h.mem.1
    unfold gauss at hg
    unfold radial D
    nlinarith only [hg,sq_nonneg (q 0+q 1/2),sq_nonneg (q 1-2),
      sq_nonneg (q 2),sq_nonneg (q 3)]
  have ht : rate q-2*K q = 6+2*P q-4*D q-q 5-2*radial q := by
    unfold rate E K P D
    ring
  linarith only [hd,hp,hr,ht,h.tiny]

theorem outer_sign (ho : outer q ≤ inner q) :
    rate q*outer q ≤ dP q := by
  have hD : 10*q 5 ≤ D q := by linarith only [ho,h.branches.2,h.pos]
  have hq : (7*q 5+D q)^2 ≤ (2*D q)^2 :=
    pow_le_pow_left₀ (by linarith [h.pos]) (by linarith [h.pos]) 2
  nlinarith only [outer_identity h.mem,sq_nonneg (q 2),sq_nonneg (P q),
    sq_nonneg (D q),mul_nonneg h.pos.le (Dpos h.mem),hq,sq_nonneg (2*P q+7*q 5+D q)]

theorem inner_sign (hi : inner q ≤ outer q) :
    rate q*inner q ≤ dinner q := by
  have he := inner_identity h.mem (show denom q ≠ 0 by linarith [h.divisor])
  have ht := mul_le_mul_of_nonneg_right (h.inner_rate hi) (sq_nonneg (q 2))
  linarith only [he,ht,h.error_bound,mul_nonneg h.pos.le (Dpos h.mem),
    sq_nonneg (q 2),sq_nonneg (P q),sq_nonneg (D q),sq_nonneg (P q+D q)]

end Small
end BianchiAttractor

