module
public import Transition.ClockUniform

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Initial data criterion for clock matching. The reference clock and
physical radius are both fixed at the central time. The size condition
accounts separately for growth of normalized background errors and
relative error in the radius. -/

variable {M m L ε : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

/-- The total comparison error is a constant times the initial error
times an exponential with rate depending only on the chosen mass bound. -/
theorem error_eq (M L ε : ℝ) :
    error M L (Background.error M ε (L+2)) =
      (8+4*M^2) * ε * exp ((Background.rate M+1)*(L+2)) := by
  rw [error,loss,Background.error,add_mul (Background.rate M) 1,one_mul,exp_add (Background.rate M * (L+2))]
  ring

theorem of_initial (hm : |m| ≤ M) (hL : 0 ≤ L)
    (hs : Background.SolvesOn (fun s => (A s).U) (fun s => (A s).e)
      (fun s => (A s).N) (L+2))
    (hc : ContinuousOn (fun s => (A s).c) (window L))
    (dc : ∀ s ∈ Ico (-(L+2)) (L+2), |(A s).e| < 1 →
      HasDerivWithinAt (fun u => (A u).c) ((A s).lam * (A s).c) (Ici s) s)
    (hR : ContinuousOn R (window L)) (h₀ : R 0 = 1)
    (dR : ∀ u ∈ source L, HasDerivAt R (-(A u).c / (1-(A u).e^2)) u)
    (hU : ‖(A (-(L+2))).U - Background.taub m (-(L+2))‖ ≤ ε)
    (he : |(A (-(L+2))).e| ≤ ε) (hN : |(A (-(L+2))).N| ≤ ε)
    (hi : |(A (-(L+2))).c * exp (-(L+2)) - 1| ≤ ε)
    (hsmall : (8+4*M^2) * ε * exp ((Background.rate M+1)*(L+2)) ≤ 1/2) :
    Close M m L (Background.error M ε (L+2)) A R ∧
      error M L (Background.error M ε (L+2)) ≤ 1/2 := by
  rw [← error_eq] at hsmall
  have he₀ := (abs_nonneg _).trans he
  let D := Background.error M ε (L+2)
  have hd : 0 ≤ D := mul_nonneg he₀ (exp_pos _).le
  have hd₁ : 2*D ≤ loss L D :=
    le_mul_of_one_le_right (by positivity) (one_le_exp (by linarith))
  have hd₂ : 4*loss L D ≤ error M L D :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (by unfold loss; positivity)

  change error M L D ≤ 1/2 at hsmall
  have hb := Background.compare_speed hm (show 0 ≤ L+2 by linarith) hs hc dc hU he hN hi
    (show D < 1/2 by linarith)
  refine ⟨⟨⟨hL,?_,fun u hu => (hb u hu).2.2.2.1,fun u hu => (hb u hu).2.1,hR,h₀,dR⟩,
    hm,fun u hu => (hb u hu).1,fun u hu => (hb u hu).2.2.1⟩,hsmall⟩
  change loss L D ≤ 1/4
  linarith

end Transition.Clock
