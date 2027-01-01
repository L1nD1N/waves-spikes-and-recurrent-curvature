module
public import Bianchi32.FreeJetStop

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Estimates at the scale of a full sample. Only the time derivative
requires the sharp dependence on x rather than a rough power of T. -/

variable {f : ℝ → Data} {x A : ℝ} {τ : ℝ → ℝ} {a : Free.Face} {c s : ℝ}

variable (p : Plan)

theorem Plan.free_err : p.scale.err ≤ 1 / p.T := by
  rw [le_div_iff₀ p.T0,mul_comm]
  exact p.coeff_err (single p.T1 (by decide))

theorem Plan.free_norm : 10^6 * Free.tiny (p.w/2) ≤ 1 / p.T := by
  rw [le_div_iff₀ p.T0,mul_comm]
  exact p.coeff_tiny (single p.T1 (by decide))

theorem Plan.norm_scale (hA : 0 < A) {D : ℝ} (hd : D ≤ p.T^4*A) :
    10^6 * Free.tiny (p.w/2) * D ≤ A / p.T := by
  rw [le_div_iff₀ p.T0]
  have h1 := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10^6) (Free.tiny_pos (p.w/2)).le)
  linarith only [mul_le_mul_of_nonneg_right h1 p.T0.le,
    mul_le_mul_of_nonneg_right (p.coeff_tiny (power p.T1 (by decide : 5 ≤ 12))) hA.le]

theorem Plan.free_tall : 1000*p.T^2 ≤ p.T^4 :=
  mul_le p.T1 (by linarith only [p.huge]) (by decide)

theorem Plan.free_two {i : ℕ} (h : i ≤ 10000) : p.x^i*p.T ≤ p.T^2 := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right (p.xp h) p.T0.le

theorem Plan.residual_scale (hA : 0 < A) {D : ℝ} (hd : D ≤ p.x^50*A) :
    21*p.scale.err*p.scale.B*p.scale.H*D ≤ A/p.T := by
  have hb : 42*p.x^57 ≤ 42*p.T :=
    mul_le_mul_of_nonneg_left (p.xp (by decide)) (by norm_num)
  have hc : 42*p.x^57*p.T^2 ≤ p.T^20 := by
    refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
    rw [mul_assoc,←pow_succ']
    exact mul_le p.T1 (by linarith only [p.huge]) (by decide)
  have he := p.scale.err_pos
  have ht := p.T0
  have hx := p.x0
  change 21*p.scale.err*p.x^7*(2*p.T)*D ≤ _
  rw [le_div_iff₀ ht]
  calc
    _ ≤ 21*p.scale.err*p.x^7*(2*p.T)*(p.x^50*A)*p.T := by gcongr
    _ = 42*p.x^57*p.T^2 * p.scale.err * A := by ring
    _ ≤ A := mul_le_of_le_one_left hA.le (p.coeff_err hc)

variable (h : Free.Stops f x τ p.scale a c s) (hs : s ≤ p.scale.H) (hf : Smooth f x)
    (hut : Free.Above (p.w/2) (jet f x).Y) (hA : 0 < A) (ha : |(jet f x).a| ≤ A)
    (hU : limW (jet f x).U (p.x^50*p.T*A))

include h hs hf hut hA ha hU

theorem free_resid (i : Wall) :
    |deriv (fun y => Free.posErr (f y) (τ y) i) x| ≤ A/p.T ∧
    |deriv (fun y => Free.dirErr (f y) (τ y) i) x| ≤ A/p.T := by
  have hh := p.residual_scale hA (jet_scaled p hf hut hA ha hU)
  exact ⟨(h.pos_deriv hf hs i).trans hh,(h.dir_deriv hf hs i).trans hh⟩

theorem free_clock :
    |deriv τ x| ≤ p.x^80*p.T*A := by
  have hb : 40*p.x^57 ≤ p.x^80 :=
    mul_le p.x1 (by linarith only [p.large]) (by decide)
  have hc := jet_scaled p hf hut hA ha hU
  have ht := p.T0
  have hx := p.x0
  refine (h.time_deriv hf hs).trans ?_
  change 20*p.x^7*(2*p.T)*_ ≤ _
  calc
    _ ≤ 20*p.x^7*(2*p.T)*(p.x^50*A) := by gcongr
    _ = 40*p.x^57*p.T*A := by ring
    _ ≤ p.x^80*p.T*A := by gcongr

theorem free_output_norm :
    Free.initialNorm (shift f τ) x ≤ p.T^4*A := by
  have ht := p.T0
  have hta : A/p.T ≤ A := div_le_self hA.le p.T1
  have hu := mul_le_mul_of_nonneg_right p.free_tall hA.le
  have huv := mul_le_mul_of_nonneg_right (single p.T1 (by decide : 1 ≤ 2)) hA.le
  have hv := le_mul_of_one_le_left hA.le p.T1
  have hr := (free_clock p h hs hf hut hA ha hU).trans
    (mul_le_mul_of_nonneg_right (p.free_two (by decide)) hA.le)
  refine Free.initialNorm_le (fun i => ?_) (fun i => ?_)
  · have h1 := (hU i).trans (mul_le_mul_of_nonneg_right (p.free_two (by decide)) hA.le)
    have h2 : |deriv τ x * Free.velocity f 0 i x| ≤ p.T^2*A*6 := by
      rw [abs_mul]
      exact mul_le_mul hr (Free.vel_bound (Free.sector (f x) 0) i) (abs_nonneg _) (by positivity)
    have h3 : |τ x * deriv (Free.velocity f 0 i) x| ≤ 10*p.T*(100*A) := by
      rw [abs_mul]
      exact mul_le_mul (free_time p h hs) (jet_velocity p hf hut hA ha hU i)
        (abs_nonneg _) (by positivity)
    have h4 := (free_resid p h hs hf hut hA ha hU i).1
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 2 ≤ p.T by linarith only [p.huge]) ht.le) hA.le
    rw [←jet_pos,free_coord p h hf]
    rw [abs_le] at h1 h2 h3 h4 ⊢
    constructor <;> linarith only [h1,h2,h3,h4,hu,hh,hta,hv,hA]
  · have h1 := (free_resid p h hs hf hut hA ha hU i).2
    rw [←free_tangent p h hf i,abs_le] at h1
    have h2 := abs_le.mp (jet_velocity p hf hut hA ha hU i)
    rw [abs_le]
    constructor <;> linarith only [h1,h2,hu,huv,hta,hv,hA]

end Bianchi32.Quant
