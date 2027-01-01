module
public import Repeated.RealBase
public import Repeated.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Repeated
open Filter

/-- Growth of a real observation with index loss of any power above one quarter. -/
def PointGrows (T : ℕ → ℝ) (y : ℕ → ℝ) : Prop :=
  Tendsto y atTop atTop ∧ ∃ c : ℝ, 0 < c ∧
    ∀ p : ℝ, 1/4 < p → ∀ᶠ j in atTop, c * (T j)^2 ≤ (j:ℝ)^(4*p) * (y j)^4

/-- Exponential determinant growth gives divergence even with the loss at p = 1.
The lower bound in Hubble time keeps the full range of exponents. -/
theorem point_growth {x : Data} {T : ℕ → ℝ} {q : BianchiZero.State} {P : ℕ → Mat}
    {y : ℕ → ℝ} (h : Expands x T P) (r : Returns x T q) (hy : ∀ j, 0 ≤ y j)
    (hb : ∀ p : ℝ, 1 / 4 < p → ∀ᶠ j in atTop,
      ‖(P j).det‖ ≤ (j : ℝ) ^ (4 * p) * (y j)^4) : PointGrows T y := by
  obtain ⟨he, c, hc, ht⟩ := h.lower r
  refine ⟨?_, c, hc, fun p hp => ?_⟩
  · have hg := (tendsto_exp_div_rpow_atTop (4 * 1)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hg.eventually (eventually_ge_atTop (b^4)), he, hb 1 (by norm_num),
      eventually_gt_atTop 0] with j hj h₁ h₂ hj'
    have hpos : 0 < (j : ℝ) ^ (4 * (1 : ℝ)) := by positivity
    exact le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (hy j)
      (hj.trans ((div_le_iff₀' hpos).mpr (h₁.trans h₂)))
  · filter_upwards [ht, hb p hp] with j h₁ h₂
    exact h₁.trans h₂

end Repeated
