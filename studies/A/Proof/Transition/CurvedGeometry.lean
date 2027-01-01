module
public import Transition.CurvedGauss
public import Transition.CurvedMotion
public import Transition.CurvedFormsMatrix
public import Transition.CurvedObserve

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Filter Set
open scoped Real Topology Matrix

/-! # Geometric meaning of the readings in the frame equations

The starting point is the spatial bracket and second fundamental form
in the areal frame. The numerical labels below are the real and
imaginary parts of the complex quadratic and cubic traces. -/

def curvatureMatrix (q : Jet) (γ : ℝ → Jet) :=
  Complex.ofRealHom.mapMatrix (Gauss.electricSum q γ) +
    Complex.I • Complex.ofRealHom.mapMatrix (Gauss.magneticSum q γ)

def contractions (q : Jet) (γ : ℝ → Jet) : Weyl.Triple :=
  let Z := curvatureMatrix q γ
  (8*(Matrix.trace (Z^2)).re,8*(Matrix.trace (Z^2)).im,(Matrix.trace (Z^3)).im)

theorem contractions_eq {q : Jet} {γ : ℝ → Jet} (h : Gauss.SpatialAt q γ) :
    contractions q γ = traces q := by
  rw [contractions,curvatureMatrix,h.electric_eq,h.magnetic_eq,traces,forms_complex]
  rfl

theorem interior_contractions {L u : ℝ} {A : ℝ → Base ℝ} (he : Clock.Evolution L A)
    (hr : Interior.RegularWindow L A) (hu : u ∈ Clock.source L) :
    contractions (state (A u)) (fun s => state (A (u + s * (-(A u).e)))) =
      traces (state (A u)) := by
  exact contractions_eq (Gauss.spatial_orbit (state_deriv he hr hu)
    (hr u (Ioo_subset_Icc_self hu)).2.2.2.1)

/-- The signed response is the first variation of a projected ratio
of Gauss and Codazzi contractions. A displacement along the background
time is allowed. This is a jet statement, local to the observation. -/
theorem geometric_variation (s : Weyl.Degree) {a : Base ℝ} (hr : Regular a)
    (κ : ℝ) (v : Aug ℂ) (imag : Bool) (τ : ℝ)
    {q : ℝ → Jet} {γ : ℝ → ℝ → Jet} {p : ℝ → ℝ}
    (hγ : ∀ r, Gauss.SpatialAt (q r) (γ r))
    (hq : q 0 = state a)
    (dq : HasDerivAt q (perturb a κ v imag + τ • motion a) 0)
    (dp : HasDerivAt p (varLapse v imag + τ * lapseD a) 0) :
    HasDerivAt (fun r =>
      let c := contractions (q r) (γ r)
      Weyl.ratio s c.1 c.2.1 c.2.2 - rate s (state a) (motion a) / speed a *
        (Real.log c.1 - 4 * p r)) (response s a κ v imag) 0 := by
  simp only [fun r => contractions_eq (hγ r)]
  exact response_deriv s traces_smooth hr κ v imag τ hq dq dp

/-- The measured input is uniformly bounded above and separated from
zero in the very same four coordinates imposed on the interior cut. -/
theorem incident_bounds (L : ℝ) :
    1/6 ≤ ‖canonical (Weyl.frequency L) (-L)‖ ∧
      ‖canonical (Weyl.frequency L) (-L)‖ ≤ 2*Weyl.inputBound := by
  let y := Wave.data (Weyl.frequency L) (-L)
  let v := canonical (Weyl.frequency L) (-L)
  have hlo : 1/3 ≤ ‖y‖ := by
    simpa only [mid_freq,mid_start] using Weyl.input_lower (mid L)
  have hhi : ‖y‖ ≤ Weyl.inputBound := by
    simpa only [mid_freq,mid_start] using Weyl.input_bound (mid L)
  have h₀ : ‖v 0‖ = ‖y 0‖ := by simp [v,canonical,y]
  have h₁ : ‖v 1‖ = ‖y 1‖ := by simp [v,canonical,y]
  have h₂ : ‖v 2‖ = 1/2*‖y 2‖ := by
    simp [v,canonical,y,Weyl.input_frequency]
  have h₃ : ‖v 3‖ = 2*‖y 3‖ := by
    simp [v,canonical,y,Weyl.input_frequency]
    ring
  have H (i : Fin 4) : ‖v i‖ ≤ 2*‖y‖ ∧ ‖y i‖ ≤ 2*‖v‖ := by
    have hu := norm_le_pi_norm y i
    have hv := norm_le_pi_norm v i
    have hn := norm_nonneg (y i)
    fin_cases i <;> simp only [Fin.reduceFinMk] at hu hv hn ⊢ <;> constructor <;> linarith
  have ha := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*‖y‖)).mpr
    (fun i => (H i).1)
  have hb := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*‖v‖)).mpr
    (fun i => (H i).2)
  change 1/6 ≤ ‖v‖ ∧ ‖v‖ ≤ 2*Weyl.inputBound
  constructor <;> linarith

end Transition.Curved
