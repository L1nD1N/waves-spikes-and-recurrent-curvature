module
public import Bianchi32.QuantTerminal

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Central.Final

/-! Uniform angular width and vanishing transverse derivatives. All
constants are fixed before the number of blocks is chosen. -/

variable {O : Set Data} {W : Occ.Window O} {l : Ladder W} {p : Plan}
  {K i : ℕ} {d : Data} {c : Center} {r ρ ε x δ : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}
  {C : Set Center} {h : Trace l K c}

def viewRadius (l : Ladder W) (δ ρ : ℝ) := δ*ρ / (8000*l.t 0)
def viewConstant (ρ : ℝ) := 1 + 600/ρ

theorem viewRadius_pos (l : Ladder W) (hd : 0 < δ) (hp : 0 < ρ) :
    0 < viewRadius l δ ρ := by have := l.tp 0; unfold viewRadius; positivity

theorem viewConstant_big (hp : 0 < ρ) : 1 ≤ viewConstant ρ :=
  le_add_of_nonneg_right (by positivity)

namespace Ribbon
variable (H : Ribbon h D K f r) (A : Chart c (l.t K) ρ f (Icc (-r) r) 0)
include H A

theorem fast (hx : x ∈ Icc (-r) r) :
    D x * (ρ*l.t K) ≤ 2*|deriv A.p x| := by
  have hc := (H.row x hx).1.control
  have he := hc.lower
  have hw := (H.terminal_tangent A hx).1
  have hh : 1 ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs : D x * (ρ*l.t K) ≤ D x * (jet f x).j :=
    mul_le_mul_of_nonneg_left (A.support _ hx).le hc.dp.le
  rw [hw,abs_mul,abs_of_pos (by positivity : 0 < √3)]
  linarith only [hs,he,mul_le_mul_of_nonneg_right (slack_small K) (mul_pos hc.dp hc.past).le,
    mul_pos hc.dp hc.past,mul_le_mul_of_nonneg_left hh (abs_nonneg (jet f x).a)]

theorem spread (hp : 0 < ρ) (hr : 0 < r) (he : l.t K*r = δ)
    (hd : Rates l D r) (hx : x ∈ Icc (-r) r) :
    2 * viewRadius l δ ρ ≤ r * |deriv A.p x| := by
  have ht := l.tp 0
  have hδ := (mul_pos (l.tp K) hr).trans_eq he
  have hf := mul_le_mul_of_nonneg_right (H.fast A hx) hr.le
  have hb := mul_le_mul_of_nonneg_right (hd _ hx).2 (mul_pos hδ hp).le
  rw [←he] at hb ⊢
  unfold viewRadius
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hb,mul_le_mul_of_nonneg_left hf ht.le]

theorem flat (hp : 0 < ρ) (hx : x ∈ Icc (-r) r) :
    300 * (jet f x).b ≤ viewConstant ρ * taper K * |deriv A.p x| := by
  have hc := (H.row x hx).1.control
  have hh : 600 ≤ viewConstant ρ * ρ := by
    rw [viewConstant,add_mul,div_mul_cancel₀ _ hp.ne']
    linarith
  have h₁ := mul_le_mul_of_nonneg_left (H.fast A hx) (taper_pos K).le
  have h₂ := mul_le_mul_of_nonneg_right hc.drift hp.le
  change (jet f x).b * ρ ≤ D x * (l.t K * taper K) * ρ at h₂
  have h₃ := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (taper_pos K).le (abs_nonneg (deriv A.p x)))
  apply le_of_mul_le_mul_right _ hp
  linarith only [h₁,h₂,h₃]

theorem direct (hp : 0 < ρ) (hr : 0 < r) (he : l.t K*r = δ) (hd : Rates l D r)
    (x : ℝ) (hx : x ∈ Icc (-r) r) :
    DifferentiableAt ℝ A.p x ∧ DifferentiableAt ℝ A.q x ∧ DifferentiableAt ℝ A.lam x ∧
    2*viewRadius l δ ρ ≤ r * |deriv A.p x| ∧
    |deriv A.q x| ≤ viewConstant ρ * (3/4)^K * |deriv A.p x| ∧
    |deriv A.lam x| ≤ viewConstant ρ * (3/4)^K * |deriv A.p x| := by
  obtain ⟨h₁,h₂,h₃⟩ := A.diff x hx
  obtain ⟨_,hq,hl⟩ := H.terminal_tangent A hx
  exact ⟨h₁,h₂,h₃,H.spread A hp hr he hd hx,hq.trans (H.flat A hp hx),hl.trans (H.flat A hp hx)⟩

end Ribbon

theorem late_scale (l : Ladder W) (K : ℕ) : (K:ℝ)+1 < l.t K/2 := by
  induction K with
  | zero =>
    rw [Nat.cast_zero]
    have h₁ : 10^60 ≤ l.t 0 := (l.atIndex 0 0).huge
    linarith only [h₁]
  | succ k ih =>
    rw [l.twice,Nat.cast_succ]; linarith only [ih,Nat.cast_nonneg (α := ℝ) k]

theorem Ribbon.late (H : Ribbon h D K f r) (x : ℝ) (hx : x ∈ Icc (-r) r) :
    LateState O K (f x) :=
  (H.origin _ hx).late (by linarith only [late_scale l K,(h.range K le_rfl).1])

end Bianchi32.Quant

