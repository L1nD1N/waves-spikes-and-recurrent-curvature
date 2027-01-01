module
public import Nonlinear.WedgePlane
public import Nonlinear.EhlersSpin
import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open Transition Transition.Curved Transition.Tilt Ehlers

/-! The limiting first jets in group time τ and the scaled variable p = εΛ.
The real argument α below is √3 times the seed ratio b/a divided by two. -/

/-- The limiting tilted background on the zero twist face. -/
def wall (X W : ℝ) : Base ℝ := ⟨(face X W).1,0,1,0⟩

def timeJet (X W d : ℝ) := face (-d * W^2) (d * X * W)
def clockTime (X W d : ℝ) := d * (2 + X + (X^2 + W^2)/2)

/-- The time direction comes from the full tilted evolution at c = N = 0. -/
theorem time_jet (X W d : ℝ) :
    state (wall X W) = face X W ∧
    d • motion (wall X W) = timeJet X W d ∧
    -2*d*lapseD (wall X W) = clockTime X W d := by
  constructor
  · simp [state, wall, twist, Base.e, face]
  constructor
  · ext i <;> try fin_cases i
    all_goals simp [motion, timeJet, wall, twist, face, Base.B, Base.e, unmix, mix, J, F]
    ring
  · simp [wall, clockTime, lapseD, Base.M, face, dot]
    ring

def axis (α : ℝ) : ℂ := ⟨-α,1⟩
def rotated (X W α p : ℝ) : Jet :=
  (spin (phase p (axis α)) (face X W).1,0,0)
def clockShift (α p : ℝ) := - Real.log (Complex.normSq (den p (axis α)))
def spinJet (X W : ℝ) := face (-2 * W) (2 * X)

theorem rotated_zero (X W α : ℝ) : rotated X W α 0 = face X W := by
  simp [rotated, spin, phase, den, face, V, T]

theorem phase_at_zero (α : ℝ) :
    HasDerivAt (fun p : ℝ => phase p (axis α)) (-2*Complex.I) 0 := by
  have ha : HasDerivAt (fun p : ℝ => den p (axis α)) (axis α) 0 := by
    simpa [den] using (((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (axis α)).const_add 1)
  have hc := ha.star
  rw [Complex.star_def] at hc
  apply (hc.fun_div ha (by simp [den])).congr_deriv
  simp [den]
  apply Complex.ext <;> norm_num [axis]

/-- At zero parameter the Mobius rotation acts by −2i. -/
theorem spin_jet (X W α : ℝ) :
    HasDerivAt (rotated X W α) (spinJet X W) 0 := by
  have h := (phase_at_zero α).mul_const (V (face X W).1)
  have h₁ := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have h₂ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · apply h₁.congr_deriv
    simp [V, face]
  · simp [spin, T, face]
    exact hasDerivAt_const _ _
  · simp [spin, T, face]
    exact hasDerivAt_const _ _
  · apply h₂.congr_deriv
    simp [V, face]

theorem clock_jet (α : ℝ) : HasDerivAt (clockShift α) (2*α) 0 := by
  have he : clockShift α = fun p => -Real.log ((1-α*p)^2+p^2) := by
    funext p
    simp [clockShift, Complex.normSq_apply, den, axis]
    ring_nf
  rw [he]
  have h := hasDerivAt_id' (0:ℝ)
  apply (((((h.const_mul α).const_sub 1).pow 2).fun_add (h.pow 2)).log (by norm_num)).neg.congr_deriv
  norm_num

/-- The measured first derivative follows from the actual Mobius action. -/
theorem spin_readings (X W α χ : ℝ) (hf : (scalars (face X W)).1 ≠ 0) :
    HasDerivAt (fun p => readings (rotated X W α p) (χ + clockShift α p))
      (response (face X W) (spinJet X W) (2*α)) 0 := by
  simpa only [rotated_zero] using readings_deriv (spin_jet X W α)
    ((clock_jet α).const_add χ) (by rwa [rotated_zero])

end Nonlinear.Wedge
