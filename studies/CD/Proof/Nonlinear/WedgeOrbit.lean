module
public import Nonlinear.WedgeJet

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Transition.Curved Transition.Tilt

/-! The exact transformed curvature jet, expressed in the regular chart.
The seed clock fixes the constant scale of the lapse. -/

variable (x : Bianchi32.Data) (ε t ξ : ℝ)

def param := ε * (seedGroupZ x t ξ).im
def point : Node :=
  (orbit x t, Real.sqrt 3 / 2 * (orbit x t 3 / orbit x t 5), param x ε t ξ)

theorem point_admissible : admissible (point x ε t ξ) :=
  ⟨(seedInterior x t).d.ne', (seedInterior x t).delta, (seedInterior x t).e⟩

theorem point_den :
    Ehlers.den (point x ε t ξ).2.2 (axis (point x ε t ξ).2.1) =
      Ehlers.den ε (seedGroupZ x t ξ) := by
  apply Complex.ext <;> simp only [Ehlers.den, point, param, seedGroupZ, seedTwist, axis,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im] <;> ring

theorem point_rotation :
    rotation (point x ε t ξ) = Ehlers.phase ε (seedGroupZ x t ξ) := by
  rw [rotation, Ehlers.phase, point_den]
  rfl

theorem point_shift :
    correction (point x ε t ξ) = -2 * Real.log ‖Ehlers.den ε (seedGroupZ x t ξ)‖ := by
  rw [correction, clockShift, point_den, Complex.normSq_eq_norm_sq, Real.log_pow]
  norm_num

def profile : Ehlers.Profile := fun p => Ehlers.transfer ε (seedProfile x p)

theorem point_current : (curvatureJet (point x ε t ξ)).1 =
    (profile x ε (seedGroupPoint x t ξ)).U := by
  change _ = reading x ε t ξ
  rw [reading_eq, curvatureJet, point_rotation]
  rfl

theorem point_twist : (curvatureJet (point x ε t ξ)).2.1 =
    -Real.sqrt (profile x ε (seedGroupPoint x t ξ)).N := by
  simp only [profile, Ehlers.transfer_N, seedGroupPoint, seedProfile_point, seedFields_N]
  change -(Real.sqrt 12 * (seedVI x t).r / Real.sqrt (seedVI x t).delta) =
    -Real.sqrt (seedVI x t).N
  rw [VI.N, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (seedInterior x t).r.le]

theorem point_EU :
    HasDerivAt (fun r => (Ehlers.spaceLine (profile x ε) (seedGroupPoint x t ξ) r).U)
      (curvatureJet (point x ε t ξ)).2.2 0 := by
  have hj := seed_space_jet x t (ξ + seedPhase x t)
  have hz : 0 < (Ehlers.spaceLine (seedProfile x) (seedGroupPoint x t ξ) 0).z.im := by
    rw [Ehlers.spaceLine_zero, seedProfile_group_z]
    exact seedGroupZ_pos x t ξ
  have hj' := (hj.transform ε hz).du
  rw [← show seedGroupPoint x t ξ = seedPoint x t (ξ + seedPhase x t) from rfl,
    Ehlers.spaceLine_zero, seedProfile_group_U, seedProfile_group_z] at hj'
  rw [curvatureJet, point_rotation]
  exact hj'

/-- The signed twist and the E derivative are computed from the transformed
areal fields. Here E is evaluated at fixed areal time. -/
def actualJet : Jet :=
  let f := profile x ε
  let y := seedGroupPoint x t ξ
  ((f y).U, -Real.sqrt (f y).N, deriv (fun r => (Ehlers.spaceLine f y r).U) 0)

theorem actualJet_eq : actualJet x ε t ξ = curvatureJet (point x ε t ξ) := by
  simp only [actualJet, (point_EU x ε t ξ).deriv, ← point_current, ← point_twist]

theorem point_time : HasDerivAt (fun u => point x ε u ξ) (timeVector (point x ε t ξ)) t := by
  refine HasDerivAt.prodMk ((orbit_path x).ode t) (HasDerivAt.prodMk ?_ ?_)
  · have ha := a_pos (orbit_path x) (orbit_pos x) t
    apply ((((orbit_path x).at_i t 3).div ((orbit_path x).at_i t 5) ha.ne').const_mul
      (Real.sqrt 3 / 2)).congr_deriv
    simp [point, field]
    field_simp
    ring
  · apply (((seedHeight_deriv x t).const_mul (Real.exp (-4*ξ))).const_mul ε).congr_deriv
    simp [point, param, seedGroupZ]
    ring

theorem point_space :
    HasDerivAt (point x ε t) ((-4*param x ε t ξ) • pVector) ξ := by
  have he := ((hasDerivAt_id' ξ).const_mul (-4)).exp
  simp only [pVector, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, mul_zero]
  refine HasDerivAt.prodMk (hasDerivAt_const _ _) (HasDerivAt.prodMk (hasDerivAt_const _ _) ?_)
  apply ((he.mul_const (seedHeight x t)).const_mul ε).congr_deriv
  simp [param, seedGroupZ]
  ring

def seedChi (x : Bianchi32.Data) (t : ℝ) :=
  6*t - 2*Sclock x t + Real.log (seedVI x t).delta

theorem seedChi_deriv :
    HasDerivAt (seedChi x) (6 - (seedVI x t).d * (seedBase x t).N) t := by
  have hd := (seedInterior x t).delta.ne'
  apply ((((hasDerivAt_id' t).const_mul 6).sub ((derivSclock x t).const_mul 2)).add
    ((Repeated.delta_deriv (x := x.val) t).log hd)).congr_deriv
  rw [Repeated.delta_prime]
  change 6*1 - 2*(2*(seedVI x t).S) +
    (4*(seedVI x t).S*(seedVI x t).delta-12*(seedVI x t).d*(seedVI x t).r^2) /
      (seedVI x t).delta = 6 - (seedVI x t).d*(seedVI x t).N
  rw [VI.N]
  field_simp
  ring

/-- h is twice the initial logarithmic Hubble scale. -/
def chi (x : Bianchi32.Data) (ε h t ξ : ℝ) :=
  h + seedChi x t - 2*Real.log ‖Ehlers.den ε (seedGroupZ x t ξ)‖

def observation (x : Bianchi32.Data) (ε h t ξ : ℝ) :=
  readings (actualJet x ε t ξ) (chi x ε h t ξ)

def wedge (x : Bianchi32.Data) (ε h t ξ : ℝ) :=
  det (deriv (fun u => observation x ε h u ξ) t)
    (deriv (observation x ε h t) ξ)

variable (h : ℝ)

theorem chi_eq :
    chi x ε h t ξ = h + seedChi x t + correction (point x ε t ξ) := by
  rw [chi, point_shift]
  ring

theorem observation_time (hf : (scalars (actualJet x ε t ξ)).1 ≠ 0) :
    let z := point x ε t ξ
    HasDerivAt (fun u => observation x ε h u ξ)
      (response (curvatureJet z) (fderiv ℝ curvatureJet z (timeVector z)) (timeClock z)) t := by
  have hj := ((jet_smooth (point_admissible x ε t ξ)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (point_time x ε t ξ)
  have hc := ((correction_smooth _).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (point_time x ε t ξ)
  simp only [observation, actualJet_eq, chi_eq] at hf ⊢
  exact readings_deriv hj (((seedChi_deriv x t).const_add h).fun_add hc) hf

theorem observation_space (hf : (scalars (actualJet x ε t ξ)).1 ≠ 0) :
    let z := point x ε t ξ
    let r := -4*param x ε t ξ
    HasDerivAt (observation x ε h t)
      (response (curvatureJet z) (r • fderiv ℝ curvatureJet z pVector) (r*pClock z)) ξ := by
  have hj := ((jet_smooth (point_admissible x ε t ξ)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt ξ (point_space x ε t ξ)
  have hc := ((correction_smooth _).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt ξ (point_space x ε t ξ)
  rw [map_smul] at hj
  rw [map_smul, smul_eq_mul] at hc
  rw [actualJet_eq] at hf
  unfold observation
  simp only [actualJet_eq, chi_eq]
  exact readings_deriv hj (hc.const_add (h + seedChi x t)) hf

/-- Exact factorization, even for the untransformed seed ε = 0. -/
theorem wedge_eq (hf : (scalars (actualJet x ε t ξ)).1 ≠ 0) :
    wedge x ε h t ξ = param x ε t ξ * factor (point x ε t ξ) := by
  rw [wedge, (observation_time x ε t ξ h hf).deriv, (observation_space x ε t ξ h hf).deriv]
  exact spatial_factor _ _ _ _ _ _

end Nonlinear.Wedge
