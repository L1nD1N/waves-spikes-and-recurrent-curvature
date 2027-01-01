module
public import Nonlinear.WedgeSpin
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open Transition Transition.Curved

/-- All entries of the limiting Jacobian and its scaled oriented determinant.
The fourth input is √3 times b/a divided by two. -/
structure Evaluation (X W d α : ℝ) (base time param : ℝ × ℝ) (value : ℝ) : Prop where
  background : scalars (face X W) = base
  timeRow : response (face X W) (timeJet X W d) (clockTime X W d) = time
  paramRow : response (face X W) (spinJet X W) (2*α) = param
  regular : (scalars (face X W)).1 ≠ 0
  wedge : coefficient (face X W) (timeJet X W d) (spinJet X W)
    (clockTime X W d) (2*α) = value
  nonzero : value ≠ 0

private theorem evaluate {X W d α : ℝ} {base time param : ℝ × ℝ} {value : ℝ}
    (h : scalars (face X W) = base)
    (ht : response (face X W) (timeJet X W d) (clockTime X W d) = time)
    (hp : response (face X W) (spinJet X W) (2*α) = param)
    (hf : base.1 ≠ 0) (hd : -4 * det time param = value) (hv : value ≠ 0) :
    Evaluation X W d α base time param value := by
  refine ⟨h, ht, hp, by rwa [h], ?_, hv⟩
  rw [coefficient, ht, hp, hd]

theorem center_positive :
    Evaluation 0 (3/2) (48/25) (25/48)
      (-441/256, -2025/64) (-7188/49, 48/25 * (3588699/2401))
      (-63575/588, 4784932/2401) (-172257552/2401) := by
  apply evaluate
  all_goals norm_num [response, timeJet, spinJet, clockTime, variation_face, scalars_face,
    E, B, dE, dB, dj, Weyl.K, Weyl.P, Weyl.K₁, Weyl.P₁, Weyl.dot, Weyl.electric,
    Weyl.magnetic, Weyl.b, Weyl.d, Weyl.j, det]

theorem center_negative :
    Evaluation 0 (-3/2) (48/25) (-25/48)
      (-441/256, 2025/64) (-7188/49, -(48/25) * (3588699/2401))
      (63575/588, 4784932/2401) (-172257552/2401) := by
  apply evaluate
  all_goals norm_num [response, timeJet, spinJet, clockTime, variation_face, scalars_face,
    E, B, dE, dB, dj, Weyl.K, Weyl.P, Weyl.K₁, Weyl.P₁, Weyl.dot, Weyl.electric,
    Weyl.magnetic, Weyl.b, Weyl.d, Weyl.j, det]

/-- At W = 0 the infinitesimal rotation has nonzero magnetic response
even though the background dual contraction vanishes. -/
theorem kasner_polynomials (X : ℝ) :
    scalars (face X 0) = (X^2*(X+2)^2*(X^2+2*X+4)/4,0) ∧
    variation (face X 0) (spinJet X 0) = (0,X^2*(X+2)^2*(X+1)*(X+4)) := by
  rw [scalars_face, spinJet, variation_face]
  constructor <;> ext <;>
    simp [E, B, dE, dB, dj, Weyl.K, Weyl.P, Weyl.K₁, Weyl.P₁, Weyl.dot, Weyl.electric,
      Weyl.magnetic, Weyl.b, Weyl.d, Weyl.j] <;> ring

def kasnerX := -4 - 2*Real.sqrt 3
def kasnerD := 2 - Real.sqrt 3

theorem kasner :
    Evaluation kasnerX 0 kasnerD 0 (9312 + 5376*Real.sqrt 3, 0)
      (12, 0) (0, 2) (-96) := by
  obtain ⟨hk, hp⟩ := kasner_polynomials kasnerX
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have he : kasnerX^2 + 8*kasnerX+4 = 0 := by
    unfold kasnerX
    linear_combination 4*hs
  have hx : kasnerX^2 = -8*kasnerX-4 := by linear_combination he
  have hy : (kasnerX+2)^2 = -4*kasnerX := by linear_combination he
  have hz : kasnerX^2+2*kasnerX+4 = -6*kasnerX := by linear_combination he
  have ha : scalars (face kasnerX 0) = (9312 + 5376*Real.sqrt 3, 0) := by
    rw [hk, hz, hy, hx]
    congr 1
    unfold kasnerX
    linear_combination (2208 + 384*Real.sqrt 3)*hs
  have hn : 9312 + 5376*Real.sqrt 3 ≠ 0 := by positivity
  have hχ : clockTime kasnerX 0 kasnerD = 6 := by
    unfold clockTime kasnerX kasnerD
    linear_combination (-2 - 2*Real.sqrt 3)*hs
  have h0 : timeJet kasnerX 0 kasnerD = 0 := by
    ext i <;> try fin_cases i
    all_goals simp [timeJet, face]
  have h₂ : (variation (face kasnerX 0) (spinJet kasnerX 0)).2 =
      2 * (scalars (face kasnerX 0)).1 := by
    rw [hp, hk]
    dsimp
    linear_combination kasnerX^2*(kasnerX+2)^2/2 * he
  apply evaluate ha
  · rw [hχ,h0]
    norm_num [response, variation, ha]
  · rw [ha] at h₂
    simp only [response, ha, h₂, show (variation (face kasnerX 0) (spinJet kasnerX 0)).1 = 0
      by rw [hp]]
    ext <;> simp
    field_simp
  · exact hn
  · norm_num [det]
  · norm_num

end Nonlinear.Wedge
