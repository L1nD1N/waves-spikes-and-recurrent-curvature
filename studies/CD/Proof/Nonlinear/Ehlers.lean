module
public import Nonlinear.EhlersSpin
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
noncomputable section
namespace Nonlinear.Ehlers
open Transition.Tilt

/-! # Exact nonlinear covariance on an areal coordinate domain

The twist potential is z = ψ + iΛ with Λ positive. The two real metric
variables are μ and l = log c. The areal wave vector U has the original
ordering (X,Y,Z,W). The equations below use the time and space derivatives
of actual functions of two real coordinates. There is no assumption of
spatial homogeneity or smallness of the real parameter.
-/

structure Fields where
  U : Vec ℝ
  z : ℂ
  μ : ℝ
  l : ℝ

namespace Fields

def c (a : Fields) := Real.exp a.l
def N (a : Fields) := Real.exp (2*a.μ)
def M (a : Fields) := 1 - dot a.U a.U/4 + a.N/4
def flux (a : Fields) := dot a.U (J a.U)/4

end Fields

/-- The transformation fixes both scalar variables. -/
def transfer (ε : ℝ) (a : Fields) : Fields :=
  ⟨spin (phase ε a.z) a.U, mobius ε a.z, a.μ, a.l⟩

@[simp] theorem transfer_c (ε : ℝ) (a : Fields) : (transfer ε a).c = a.c := rfl
@[simp] theorem transfer_N (ε : ℝ) (a : Fields) : (transfer ε a).N = a.N := rfl

theorem transfer_M (ε : ℝ) {a : Fields} (hz : 0 < a.z.im) :
    (transfer ε a).M = a.M := by
  unfold Fields.M
  rw [transfer_N, show (transfer ε a).U = spin (phase ε a.z) a.U from rfl, spin_energy (phase_unit ε hz)]

theorem transfer_flux (ε : ℝ) {a : Fields} (hz : 0 < a.z.im) :
    (transfer ε a).flux = a.flux :=
  congrArg (· / 4) (spin_flux (phase_unit ε hz) a.U)

/-- The log height shift gives the change in P because Λ = exp(P − s). -/
theorem log_height (ε : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Real.log (mobius ε z).im = Real.log z.im - 2*Real.log ‖den ε z‖ := by
  rw [mobius_im, Real.log_div hz.ne' (Complex.normSq_pos.mpr (den_ne ε hz)).ne',
    Complex.normSq_eq_norm_sq, Real.log_pow, Nat.cast_ofNat]

/-- A single coordinate direction with normalized complex velocity v. -/
structure Jet (g : ℝ → Fields) (v : ℂ) (dU : Vec ℝ) (dμ : ℝ) : Prop where
  du : HasDerivAt (fun r => (g r).U) dU 0
  dz : HasDerivAt (fun r => (g r).z) ((g 0).z.im*v) 0
  dmu : HasDerivAt (fun r => (g r).μ) dμ 0

namespace Jet

variable {g : ℝ → Fields} {v : ℂ} {dU : Vec ℝ} {dμ : ℝ}

/-- Package separate derivatives of ψ and Λ into a current. -/
theorem of_parts
    (du : HasDerivAt (fun r => (g r).U) dU 0)
    (dψ : HasDerivAt (fun r => (g r).z.re) ((g 0).z.im*v.re) 0)
    (dΛ : HasDerivAt (fun r => (g r).z.im) ((g 0).z.im*v.im) 0)
    (dm : HasDerivAt (fun r => (g r).μ) dμ 0) : Jet g v dU dμ := by
  refine ⟨du, ?_, dm⟩
  have H := dψ.ofReal_comp.add (dΛ.ofReal_comp.mul_const Complex.I)
  have he : (fun r => (g r).z) = (fun r => ((g r).z.re : ℂ)) +
      (fun r => ((g r).z.im : ℂ)*Complex.I) := by
    funext r
    exact (Complex.re_add_im _).symm
  rw [he]
  apply H.congr_deriv
  rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← mul_add, Complex.re_add_im]

/-- Equivalently, prescribe the derivative of log Λ on a positive neighbourhood. -/
theorem of_log (hz : ∀ᶠ r in nhds (0 : ℝ), 0 < (g r).z.im)
    (du : HasDerivAt (fun r => (g r).U) dU 0)
    (dψ : HasDerivAt (fun r => (g r).z.re) ((g 0).z.im*v.re) 0)
    (dΛ : HasDerivAt (fun r => Real.log (g r).z.im) v.im 0)
    (dm : HasDerivAt (fun r => (g r).μ) dμ 0) : Jet g v dU dμ := by
  refine of_parts du dψ ?_ dm
  have H := dΛ.exp
  rw [Real.exp_log hz.self_of_nhds] at H
  exact H.congr_of_eventuallyEq (hz.mono fun _ hr => (Real.exp_log hr).symm)

/-- The real component yields the derivative of ψ. -/
theorem twist (j : Jet g v dU dμ) :
    HasDerivAt (fun r => (g r).z.re) ((g 0).z.im*v.re) 0 := by
  apply (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 j.dz).congr_deriv
  simp

/-- The imaginary component yields the derivative of log Λ. -/
theorem logHeight (j : Jet g v dU dμ) (hz : 0 < (g 0).z.im) :
    HasDerivAt (fun r => Real.log (g r).z.im) v.im 0 := by
  apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 j.dz).log hz.ne').congr_deriv
  simp [mul_div_cancel_left₀ _ hz.ne']

theorem transform (j : Jet g v dU dμ) (ε : ℝ) (hz : 0 < (g 0).z.im) :
    Jet (fun r => transfer ε (g r)) (phase ε (g 0).z * v)
      (spinRate (phase ε (g 0).z) v (g 0).U dU) dμ :=
  ⟨spin_deriv ε hz j.du j.dz, mobius_deriv ε hz j.dz, j.dmu⟩

end Jet

abbrev Domain := ℝ × ℝ
abbrev Profile := Domain → Fields

/-- The D direction through p = (s,θ). -/
def timeLine (f : Profile) (p : Domain) (r : ℝ) := f (p.1+r,p.2)

/-- The tangent of this curve at zero is E = c ∂θ at p. -/
def spaceLine (f : Profile) (p : Domain) (r : ℝ) := f (p.1,p.2+(f p).c*r)

@[simp] theorem timeLine_zero (f : Profile) (p : Domain) : timeLine f p 0 = f p := by
  simp [timeLine]

@[simp] theorem spaceLine_zero (f : Profile) (p : Domain) : spaceLine f p 0 = f p := by
  simp [spaceLine]

/-- The full nonlinear first-order equations in the twist potential variables.
The time jet includes Dμ = M and the space jet includes momentum Eμ = −flux.
The evolution of log c is specified separately. -/
def SolutionAt (f : Profile) (p : Domain) : Prop :=
  let a := f p
  0 < a.z.im ∧
  HasDerivAt (fun r => (timeLine f p r).l) (a.N/2-1) 0 ∧
  ∃ dU eU : Vec ℝ,
    Jet (timeLine f p) (V a.U) dU a.M ∧
    Jet (spaceLine f p) (T a.U) eU (-a.flux) ∧
    dU = J eU + F a.U a.N

/-- A real fractional linear deformation takes solutions to solutions
at every point where the original equations hold. -/
theorem covariance (ε : ℝ) {f : Profile} {p : Domain} (hf : SolutionAt f p) :
    SolutionAt (fun q => transfer ε (f q)) p := by
  obtain ⟨hz, hl, dU, eU, jd, je, hw⟩ := hf
  have hd := jd.transform ε (by simpa using hz)
  have he := je.transform ε (by simpa using hz)
  rw [timeLine_zero] at hd
  rw [spaceLine_zero] at he
  refine ⟨mobius_pos ε hz, hl, _, _, ?_, ?_, spin_wave (phase ε (f p).z) _ hw⟩
  · rw [transfer_M ε hz]
    exact hd
  · rw [transfer_flux ε hz]
    exact he

/-- The two reconstruction identities use the commutator [D,E] = (N/2 − 1) E.
The first gives compatibility of the twist potential, the second that of Q
after the factor exp(−P) is removed. -/
theorem compatibility {U dU eU : Vec ℝ} {N : ℝ} (hw : dU = J eU + F U N) :
    U 0 * U 1 + dU 1 - U 2 * U 3 - eU 3 = (N/2-1)*U 1 ∧
    dU 3 - (1+U 0)*U 3 - eU 1 + U 2*U 1 = (N/2-1)*U 3 := by
  rw [hw]
  simp [J, F]
  constructor <;> ring

end Nonlinear.Ehlers
