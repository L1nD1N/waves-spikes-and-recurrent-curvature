module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Bianchi32.Transport

/-! Abstract cone estimates for comparison sequences. The roles of a, b and J
are angular speed, transverse size and support. Bounds are required only
in the cone b ≤ a. The index starts at zero and D may equal one.
For the exact flow, QuantTrace transports the actual derivatives first.
QuantArc then provides a comparison sequence with the prescribed terminal
speed. Its intermediate entries need not be values along the orbit. -/

structure Blocks (K : ℕ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  J : ℕ → ℝ
  D : ℕ → ℝ
  e : ℕ → ℝ
  spent : ℕ → ℝ
  apos : 0 < a 0
  bzero : b 0 = 0
  spzero : spent 0 = 0
  Jpos : ∀ i ≤ K, 0 < J i
  bnonneg : ∀ i ≤ K, 0 ≤ b i
  epos : ∀ i < K, 0 ≤ e i
  expand : ∀ i < K, 1 ≤ D i
  budget : ∀ i ≤ K, 0 ≤ spent i ∧ spent i ≤ 1/100
  step : ∀ i < K, spent (i+1) = spent i + e i
  small : ∀ i < K, e i ≤ (3/4)^i
  upper : ∀ i < K, J (i+1) ≤ D i * (1+2*e i) * J i
  lowerA : ∀ i < K, b i ≤ a i → (D i - e i) * a i ≤ a (i+1)
  upperB : ∀ i < K, b i ≤ a i → b (i+1) ≤ b i + e i * a i

variable {K : ℕ} (H : Blocks K)

theorem one_error {i : ℕ} (hi : i < K) : H.e i ≤ 1/100 := by
  linarith only [H.step i hi, (H.budget i hi.le).1,(H.budget (i+1) hi).2]

theorem cone (n : ℕ) (hn : n ≤ K) :
    0 < H.a n ∧ H.b n ≤ 2*H.spent n*H.a n ∧ H.b n ≤ H.a n := by
  induction n with
  | zero =>
    rw [H.bzero,H.spzero]
    exact ⟨H.apos,by simp,H.apos.le⟩
  | succ i ih =>
    obtain ⟨ha,hb,hc⟩ := ih (Nat.le_of_succ_le hn)
    have h1 := H.lowerA i hn hc
    have h2 := H.upperB i hn hc
    have hd := H.expand i hn
    have he := H.epos i hn
    have hm := one_error H hn
    have hs := H.budget (i+1) hn
    have hap := lt_of_lt_of_le (mul_pos (by linarith : 0 < H.D i - H.e i) ha) h1
    have hi : 2*H.spent i+H.e i ≤ 2*H.spent (i+1)*(H.D i-H.e i) := by
      nlinarith only [H.step i hn,he,
        mul_nonneg hs.1 (sub_nonneg.mpr hd),
        mul_le_mul_of_nonneg_right hs.2 he]
    have hbp : H.b (i+1) ≤ 2*H.spent (i+1)*H.a (i+1) := by
      linarith only [h2,hb,mul_le_mul_of_nonneg_right hi ha.le,
        mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2*H.spent (i+1) by linarith)]
    exact ⟨hap,hbp,hbp.trans (mul_le_of_le_one_left hap.le (by linarith))⟩

theorem ratio_step (i : ℕ) (hi : i < K) :
    (1-3*H.e i)*(H.a i/H.J i) ≤ H.a (i+1)/H.J (i+1) := by
  obtain ⟨ha,_,hc⟩ := cone H i hi.le
  have hj := H.Jpos i hi.le
  have hj' := H.Jpos (i+1) hi
  have he := H.epos i hi
  have hd := H.expand i hi
  have hm := one_error H hi
  have hf : 0 ≤ 1-3*H.e i := by linarith
  have hi' : (1-3*H.e i)*(H.D i*(1+2*H.e i)) ≤ H.D i-H.e i := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hd) he,
      mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1) hd) (sq_nonneg (H.e i))]
  rw [←mul_div_assoc,div_le_div_iff₀ hj hj']
  calc
    _ ≤ (1-3*H.e i)*H.a i*(H.D i*(1+2*H.e i)*H.J i) :=
      mul_le_mul_of_nonneg_left (H.upper i hi) (mul_nonneg hf ha.le)
    _ = ((1-3*H.e i)*(H.D i*(1+2*H.e i)))*H.a i*H.J i := by ring
    _ ≤ (H.D i-H.e i)*H.a i*H.J i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi' ha.le) hj.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (H.lowerA i hi hc) hj.le

theorem ratio (i n : ℕ) (hin : i ≤ n) (hn : n ≤ K) :
    (1-3*H.spent n)*(H.a i/H.J i) ≤ H.a n/H.J n := by
  have hp := div_pos (cone H i (hin.trans hn)).1 (H.Jpos i (hin.trans hn))
  induction n,hin using Nat.le_induction with
  | base => exact mul_le_of_le_one_left hp.le (by linarith [(H.budget i hn).1])
  | succ j hij ih =>
    have h0 := ih (Nat.le_of_succ_le hn)
    have hm := one_error H hn
    have h1 : 1-3*H.spent (j+1) ≤ (1-3*H.e j)*(1-3*H.spent j) := by
      nlinarith only [H.step j hn,mul_nonneg (H.epos j hn) (H.budget j (Nat.le_of_succ_le hn)).1]
    refine le_trans (mul_le_mul_of_nonneg_right h1 hp.le) ?_
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left h0 (by linarith)) (ratio_step H j hn)

theorem expansion (i : ℕ) (hi : i ≤ K) :
    H.a i * H.J K ≤ 2 * H.a K * H.J i := by
  have h := ratio H i K hi le_rfl
  have h' : (1:ℝ)/2*(H.a i/H.J i) ≤ H.a K/H.J K :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [(H.budget K le_rfl).2] :
      (1:ℝ)/2 ≤ 1-3*H.spent K) (div_pos (cone H i hi).1 (H.Jpos i hi)).le) h
  rw [←mul_div_assoc,div_le_div_iff₀ (H.Jpos i hi) (H.Jpos K le_rfl)] at h'
  linarith only [h']

/-- The neutral component becomes small at the final scale. -/
theorem flattening {C : ℝ} (hc : 0 < C)
    (hj : ∀ i ≤ K, H.J i ≤ C * 2^i) :
    H.b K * H.J K ≤ 4*C*H.a K * (3/2)^K := by
  suffices hh : ∀ n ≤ K, H.b n * H.J K ≤ 4*C*H.a K*(3/2)^n from hh K le_rfl
  intro n hn
  have hp := (cone H K le_rfl).1
  induction n with
  | zero => rw [H.bzero,zero_mul]; positivity
  | succ i ih =>
    have hi := Nat.le_of_succ_le hn
    have h1 := mul_le_mul_of_nonneg_right (H.upperB i hn (cone H i hi).2.2)
      (H.Jpos K le_rfl).le
    have h2 := mul_le_mul_of_nonneg_left (expansion H i hi) (H.epos i hn)
    have hi' := hj i hi
    have h3 : H.e i*(2*H.a K*H.J i) ≤ 2*C*H.a K*(3/2)^i := by
      calc
        _ ≤ (3/4)^i*(2*H.a K*(C*2^i)) := by
          exact mul_le_mul (H.small i hn)
            (mul_le_mul_of_nonneg_left hi' (by positivity))
            (by have := H.Jpos i hi; positivity) (by positivity)
        _ = _ := by
          rw [show (3:ℝ)/2 = (3/4)*2 by norm_num,mul_pow]
          ring
    rw [pow_succ]
    linarith only [ih hi,h1,h2,h3]

end Bianchi32.Transport

