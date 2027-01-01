module
public import Bianchi32.QuantControl
public import Bianchi32.QuantSchedule

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! Each discrete flight or collision consumes the same allowance within
one block. At every dyadic change, the remaining room covers all possible
stops, including the last horizontal section. -/

def taper (i : ℕ) := (3/4:ℝ)^i
def slack (i : ℕ) := (1-taper i)/8
def debit (p : Plan) (n : ℕ) := (n:ℝ)*(2000*p.eps)
def limitQ (p : Plan) (i n : ℕ) := slack i + debit p n
def limitE (p : Plan) (i n : ℕ) := p.T*taper i + debit p n*p.T

theorem taper_pos (i : ℕ) : 0 < taper i := by unfold taper; positivity
theorem taper_one (i : ℕ) : taper i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem taper_next (i : ℕ) : taper (i+1) = taper i*(3/4) := pow_succ _ _
theorem slack_small (i : ℕ) : slack i ≤ 1/8 := by
  unfold slack; linarith only [taper_pos i]


theorem limitQ_zero (p : Plan) (i : ℕ) : limitQ p i 0 = slack i := by simp [limitQ,debit]
theorem limitE_zero (p : Plan) (i : ℕ) : limitE p i 0 = p.T*taper i := by simp [limitE,debit]

theorem limitQ_succ (p : Plan) (i n : ℕ) :
    limitQ p i (n+1) = limitQ p i n + 2000*p.eps := by
  simp only [limitQ,debit,Nat.cast_succ]; ring
theorem limitE_succ (p : Plan) (i n : ℕ) :
    limitE p i (n+1) = limitE p i n + 2000*p.eps*p.T := by
  simp only [limitE,debit,Nat.cast_succ]; ring

structure Funded (p : Plan) (i : ℕ) : Prop where
  pay : ∀ n : ℕ, (n:ℝ) ≤ p.x^8 → debit p n ≤ taper i/32

variable {p : Plan} {i j k n : ℕ}

theorem Funded.finish (h : Funded p i) (hn : (n:ℝ) ≤ p.x^8) :
    limitQ p i n ≤ slack (i+1) ∧ limitE p i n ≤ (2*p.T)*taper (i+1) := by
  unfold limitQ limitE slack
  rw [taper_next]
  constructor
  · linarith only [h.pay n hn]
  · linarith only [mul_le_mul_of_nonneg_right (h.pay _ hn) p.T0.le,mul_pos p.T0 (taper_pos i)]

theorem Funded.safe (h : Funded p i) (hn : (n:ℝ) ≤ p.x^8) :
    limitQ p i n ≤ 1/4 :=
  (h.finish hn).1.trans (by linarith only [slack_small (i+1)])

theorem debit_bound (p : Plan) (hn : (n:ℝ) ≤ p.x^8) :
    debit p n * 32 ≤ (p.w^5000/p.T)/p.w := by
  have hw := p.w0
  have ht := p.T0
  have hh : (n:ℝ) ≤ p.w^8 := hn.trans (pow_le_pow_left₀ p.x0.le p.le 8)
  have he : 64000*p.w^8 ≤ p.w^9 := mul_le p.w1 (by linarith only [p.big]) (by decide)
  have hm := (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 64000 by norm_num)).trans he
  unfold debit Plan.eps
  field_simp
  linarith only [hm,power p.w1 (by decide : 9 ≤ 2999)]


namespace Ladder

variable {O : Set Data} {W : Occ.Window O} (l : Ladder W)

theorem half : l.c^5000 ≤ 3/2 := by
  have he : (l.c^5000)^2 = 2 := by rw [←pow_mul]; exact l.power
  nlinarith only [he,sq_nonneg (l.c^5000-3/2)]

theorem slow (i : ℕ) : (l.w i)^5000 / l.t i ≤ Quant.taper i := by
  rw [div_le_iff₀ (show 0 < l.t i from (l.atIndex 0 i).T0),w,mul_pow,pow_right_comm,l.scale]
  have hy : 1 ≤ l.Y := by linarith only [l.base,l.larger]
  have hh : l.Y^5000 ≤ l.t 0 := by
    simpa only [t,w,pow_zero,mul_one] using Quant.power hy (by decide : 5000 ≤ 10000)
  have ht := pow_le_pow_left₀ (pow_nonneg l.cp.le 5000) l.half i
  apply le_trans (mul_le_mul hh ht (pow_nonneg (pow_nonneg l.cp.le _) _)
    (show 0 ≤ l.t 0 from (l.atIndex 0 0).T0.le))
  rw [Quant.taper,show (3:ℝ)/2 = (3/4)*2 by norm_num,mul_pow]; exact le_of_eq (by ring)

theorem funded (K i : ℕ) : Funded (l.atIndex K i) i := by
  let p := l.atIndex K i
  refine ⟨fun n hn => (le_div_iff₀ (by norm_num)).mpr ?_⟩
  exact (debit_bound p hn).trans ((div_le_self (by have := p.w0; have := p.T0; positivity)
    p.w1).trans (l.slow i))

end Ladder

end Bianchi32.Quant

