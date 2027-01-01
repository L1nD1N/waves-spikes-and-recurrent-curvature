module
public import Bianchi32.OccSeries

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Two large parameters. The inverse angular tolerance x is tapered at
both ends of a finite series. The logarithmic cut w grows throughout it.
Only x may enter the constants in the final expansion and radius bounds. -/

structure Plan where
  x : ℝ
  w : ℝ
  T : ℝ
  large : 10^60 ≤ x
  le : x ≤ w
  long : w^10000 ≤ T
  exp : T^30 * Real.exp (-w) ≤ 1

variable {x a b : ℝ} {i j : ℕ}

theorem power (hx : 1 ≤ x) (h : i ≤ j) : x^i ≤ x^j :=
  pow_le_pow_right₀ hx h

theorem single (hx : 1 ≤ x) (h : 1 ≤ j) : x ≤ x^j := by
  simpa only [pow_one] using power hx h

theorem prod (hx : 1 ≤ x) {k : ℕ} (h : i+j ≤ k) :
    x^i*x^j ≤ x^k := by rw [←pow_add]; exact power hx h

theorem add (hx : 2 ≤ x) {k : ℕ} (h : max i j + 1 ≤ k) :
    x^i+x^j ≤ x^k := by
  have hh : 1 ≤ x := by linarith
  refine le_trans ?_ (power hh h)
  rw [pow_succ]
  linarith only [power hh (le_max_left i j),power hh (le_max_right i j),
    mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith) (max i j))]

theorem mul_le (hx : 1 ≤ x) (ha : a ≤ x) (h : i+1 ≤ j) : a*x^i ≤ x^j := by
  refine le_trans ?_ (power hx h)
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left ha (pow_nonneg (by linarith) _)

namespace Plan
variable (p : Plan)

theorem big : 10^60 ≤ p.w := p.large.trans p.le
theorem x2 : 2 ≤ p.x := by linarith only [p.large]
theorem x1 : 1 ≤ p.x := by linarith only [p.x2]
theorem x0 : 0 < p.x := by linarith only [p.x1]
theorem w2 : 2 ≤ p.w := p.x2.trans p.le
theorem w1 : 1 ≤ p.w := p.x1.trans p.le
theorem w0 : 0 < p.w := p.x0.trans_le p.le
theorem wT : p.w ≤ p.T := (single p.w1 (by decide : 1 ≤ 10000)).trans p.long
theorem xT : p.x ≤ p.T := p.le.trans p.wT
theorem T1 : 1 ≤ p.T := p.w1.trans p.wT
theorem T0 : 0 < p.T := p.w0.trans_le p.wT
theorem huge : 10^60 ≤ p.T := p.big.trans p.wT

theorem wp {i : ℕ} (hi : i ≤ 10000) : p.w^i ≤ p.T :=
  (power p.w1 hi).trans p.long
theorem xp {i : ℕ} (hi : i ≤ 10000) : p.x^i ≤ p.T :=
  (pow_le_pow_left₀ p.x0.le p.le i).trans (p.wp hi)

theorem wid : p.w^9994 ≤ (1/p.x)^6*p.T := by
  have := p.x0
  rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ this.le p.le 6)
    (pow_nonneg p.w0.le _)).trans ((prod p.w1 (by decide : 9994+6 ≤ 10000)).trans p.long)

theorem toll : 1000*(1+p.w^17+p.w) ≤ (1/p.x)^6*p.T := by
  have hh := single p.w1 (by decide : 1 ≤ 17)
  apply le_trans _ p.wid
  refine le_trans ?_ (mul_le p.w1 (show (3000:ℝ) ≤ p.w by linarith only [p.big])
    (by decide : 17+1 ≤ 9994))
  linarith only [hh,p.w1]

theorem tiny : p.T^30 * Free.tiny (p.w/2) ≤ 1 := by
  rw [Free.tiny,show -2*(p.w/2) = -p.w by ring]; exact p.exp

theorem decay {a : ℝ} (ha : a ≤ p.T^30) : a * Free.tiny (p.w/2) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ha (Free.tiny_pos _).le).trans p.tiny

theorem expx : Real.exp (-p.w) ≤ (1/p.x)^6 := by
  have := p.x0
  rw [one_div,inv_pow,←one_div,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right
    ((p.xp (by decide : 6 ≤ 10000)).trans (single p.T1 (by decide)))
    (Real.exp_pos _).le).trans p.exp

theorem rapid : p.T^20 * Free.rapid (p.w/2) (2*(2*p.T)+2) ≤ 1 := by
  have ht := p.T0
  rw [Free.rapid,show p.T^20*(400*Free.tiny (p.w/2)*(1+ (2*(2*p.T)+2))^3) =
    (p.T^20*(400*(1+ (2*(2*p.T)+2))^3))*Free.tiny (p.w/2) by ring]
  apply p.decay
  have h : 1+(2*(2*p.T)+2) ≤ p.T^2 := by
    nlinarith only [p.huge,sq_nonneg (p.T-4)]
  have he : 400 ≤ p.T := by linarith only [p.huge]
  calc
    _ ≤ p.T^20*(p.T*(p.T^2)^3) := by gcongr
    _ = p.T^27 := by ring
    _ ≤ p.T^30 := power p.T1 (by decide)

theorem basic : 100*p.x^7*Free.rapid (p.w/2) (2*(2*p.T)+2) ≤ 1 := by
  have hh := p.x0
  apply le_trans _ p.rapid
  apply mul_le_mul_of_nonneg_right _ (Free.rapid_pos _ (by have := p.T0; positivity)).le
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le p.xT 7)
    (show (0:ℝ) ≤ 100 by norm_num)) ?_
  exact mul_le p.T1 (by linarith only [p.huge]) (by decide)

end Plan

end Bianchi32.Quant

