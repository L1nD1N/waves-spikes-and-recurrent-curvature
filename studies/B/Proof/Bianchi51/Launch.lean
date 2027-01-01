module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport

/-! The two endpoints of a launch use the same unnormalized leg
parameter. A small projective denominator ratio puts the prescribed
image strictly after the normalized starting point. -/

namespace Launch

private theorem base_height (x : ℝ) : 1/4 ≤ height (base.pt x) := by
  have hd : base.den x = 1 := by simp [base,den]
  simpa only [hd,one_pow] using base.lower_height x

private theorem start (q x a b : ℝ) (ha : 0 < a) :
    let C := a / height (base.pt q)
    joint (mulW a (unitDir (base.pt q))) (unitDir (base.pt x)) b =
      mulW C (base.leg q x (b / (C * height (base.pt x)))) := by
  have hq : 0 < height (base.pt q) := lt_of_lt_of_le (by norm_num) (base_height q)
  have hx : 0 < height (base.pt x) := lt_of_lt_of_le (by norm_num) (base_height x)
  simp only [leg,unitDir,mulW,joint,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

private theorem point {g : Basis2} {x : ℝ} (hd : g.den x ≠ 0) :
    g.pt x = mulW (g.den x ^ 2) (base.pt (g.frac x)) := by
  have hb (t : ℝ) : base.pt t = Bianchi32.hp t 0 := by
    rw [←spin_one]
    simp [base,pt,num,den]
  rw [hb,pt,Basis2.frac,spin_chart _ hd]

private theorem finish {g : Basis2} {q x : ℝ} (hq : g.den q ≠ 0) (hx : g.den x ≠ 0)
    (s : ℝ) :
    g.leg q x (s / (g.den x / g.den q)^2) =
      mulW (g.den q ^ 2) (base.leg (g.frac q) (g.frac x) s) := by
  rw [leg,point hq,point hx,leg]
  simp only [joint,mulW,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

end Launch

theorem launch {q a b s : ℝ} (hq : Nonquad q) (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (x : ℝ) (g : Basis2), Nonquad x → g.Valid →
      |g.den x / g.den q| < ε →
      ∃ C t u : ℝ, 0 < C ∧ t < u ∧
        joint (Transport.mulW a (unitDir (base.pt q))) (unitDir (base.pt x)) b =
          Transport.mulW C (base.leg q x t) ∧
        g.leg q x u = Transport.mulW (g.den q ^ 2)
          (base.leg (g.frac q) (g.frac x) s) := by
  let C := a / height (base.pt q)
  have hC : 0 < C := div_pos ha (lt_of_lt_of_le (by norm_num) (Launch.base_height q))
  refine ⟨Real.sqrt (s*C/(4*b)),by positivity,?_⟩
  intro x g hx hg h
  have hq' := hq.den hg
  have hx' := hx.den hg
  have hp := Launch.base_height x
  have h₀ : 0 < height (base.pt x) := lt_of_lt_of_le (by norm_num) hp
  refine ⟨C,b/(C*height (base.pt x)),s/(g.den x / g.den q)^2,hC,?_,
    Launch.start q x a b ha,Launch.finish hq' hx' s⟩
  have h₁ := pow_lt_pow_left₀ h (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
  rw [sq_abs,Real.sq_sqrt (by positivity),lt_div_iff₀ (by positivity)] at h₁
  rw [div_lt_div_iff₀ (by positivity) (sq_pos_of_ne_zero (div_ne_zero hx' hq'))]
  linarith only [h₁,mul_le_mul_of_nonneg_left hp (mul_pos hs hC).le]

end Bianchi51
