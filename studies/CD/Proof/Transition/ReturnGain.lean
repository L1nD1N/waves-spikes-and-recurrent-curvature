module
public import Transition.PhysicalGain
public import Transition.Centered

@[expose] public section
noncomputable section
namespace Transition.PhysicalGain
open Set Filter Tilt Gain
open scoped Topology Real

/-! From data on the central slice to a growing observed signal.
Neither the near-return hypothesis nor the error budget involves a wave. -/

variable {L ε : ℕ → ℝ} {A : ℕ → ℝ → Base ℝ}

structure Center (L ε : ℝ) (a : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop where
  equations : Clock.Evolution L a
  radius : ContinuousOn R (Clock.window L)
  anchor : R 0 = 1
  dradius : ∀ u ∈ Clock.source L, |(a u).e| < 1 → HasDerivAt R (-(a u).c / (1-(a u).e^2)) u
  shear : ‖(a 0).U - Background.taub (3/2) 0‖ ≤ ε
  tilt : |(a 0).e| ≤ ε
  twist : |(a 0).N| ≤ ε
  speed : |(a 0).c - 1| ≤ ε

def centerLoss (L ε : ℝ) :=
  17 * ε * Real.exp (((Background.K (3/2) : ℝ) + 1) * (L+2))

theorem center_error (L ε : ℝ) :
    Clock.error (3/2) L (ε * Real.exp (Background.K (3/2) * (L+2))) = centerLoss L ε := by
  rw [Clock.error, Clock.loss, centerLoss, add_mul (Background.K (3/2) : ℝ) 1, one_mul,
    Real.exp_add (Background.K (3/2) * (L+2))]
  ring

theorem exists_gain_center {R : ℕ → ℝ → ℝ}
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (h : ∀ n, Center (L n) (ε n) (A n) (R n))
    (hs : ∀ n, centerLoss (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => centerLoss (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ → Op,
      (∀ n, IsTransfer (generator (Clock.matched (L n) (A n) (R n)) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (U n 0 (incoming (L n))))
        atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n) (U n 0 (incoming (L n)))) atTop atTop := by
  have hnum : 8 + 4*(3/2 : ℝ)^2 = 17 := by norm_num
  have H (n) := Clock.of_center_sharp (M := 3/2) (m := 3/2) (A := A n) (R := R n)
    (by norm_num) (hL n) (h n).equations
    (h n).radius (h n).anchor (h n).dradius (h n).shear (h n).tilt (h n).twist
    (h n).speed (by rw [hnum]; exact hs n)
  exact exists_gain_close (M := 3/2)
    (ε := fun n => ε n * Real.exp (Background.K (3/2) * (L n + 2)))
    hl (fun n => (H n).1) (fun n => (H n).2)
    (by simpa only [center_error] using hd)
    (fun n => (h n).equations.contU) (fun n => (h n).equations.contc)
    (fun n => (h n).equations.conte) (fun n => (h n).equations.contN)

end Transition.PhysicalGain
