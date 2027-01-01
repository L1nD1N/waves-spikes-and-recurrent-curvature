module

public import Nonlinear.Ehlers
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The auxiliary pulse variables, projected from the full vacuum system.
Time and space derivatives here use the coordinate lines t and θ. The
normalized spatial derivative E includes the factor c. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers Transition.Tilt

abbrev Scalar := Domain → ℝ

abbrev TimeAt (g : Scalar) (p : Domain) (a : ℝ) :=
  HasDerivAt (fun t => g (t, p.2)) a p.1

abbrev SpaceAt (g : Scalar) (p : Domain) (a : ℝ) :=
  HasDerivAt (fun θ => g (p.1, θ)) a p.2

def D (g : Scalar) (p : Domain) := deriv (fun t => g (t, p.2)) p.1

def spatial (g : Scalar) (p : Domain) := deriv (fun θ => g (p.1, θ)) p.2

def E (f : Profile) (g : Scalar) (p : Domain) := (f p).c * spatial g p

variable (f : Profile) (p : Domain)

def X := (f p).U 0
def Y := (f p).U 1
def Z := (f p).U 2
def W := (f p).U 3
def N := (f p).N
def C := Real.exp p.1 * (f p).c
def Λ := (f p).z.im
def ω := (f p).z.re
def S := X f p ^ 2 + Y f p ^ 2
def P₁ := S f p + 2 * X f p

def errX := E f (Z f) p - W f p ^ 2
def errY := E f (W f) p + Z f p * W f p
def errN := -(Z f p ^ 2 + W f p ^ 2) * N f p / 2

theorem C_pos : 0 < C f p := mul_pos (Real.exp_pos _) (Real.exp_pos _)
theorem N_pos : 0 < N f p := Real.exp_pos _

theorem c_eq : (f p).c = Real.exp (-p.1) * C f p := by
  rw [C, Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- Coordinates of (5). The three error terms are retained throughout. -/
structure Rates : Prop where
  pos : 0 < Λ f p
  dx : TimeAt (X f) p (N f p / 2 * X f p + Y f p ^ 2 + errX f p)
  dy : TimeAt (Y f) p ((N f p / 2 - 1 - X f p) * Y f p + errY f p)
  dw : TimeAt (W f) p (E f (Y f) p + (N f p / 2 + X f p) * W f p - Z f p * Y f p)
  dn : TimeAt (N f) p ((2 - S f p / 2 + N f p / 2) * N f p + errN f p)
  dc : TimeAt (C f) p (N f p / 2 * C f p)
  dh : TimeAt (Λ f) p (Λ f p * X f p)
  do' : TimeAt (ω f) p (Λ f p * W f p)
  sx : SpaceAt (X f) p (spatial (X f) p)
  sy : SpaceAt (Y f) p (spatial (Y f) p)
  sh : SpaceAt (Λ f) p (Λ f p * Z f p / (f p).c)
  so : SpaceAt (ω f) p (Λ f p * Y f p / (f p).c)

private theorem time_rate {g : Scalar} {p : Domain} {d : ℝ}
    (hd : HasDerivAt (fun r => g (p.1 + r, p.2)) d 0) : TimeAt g p d := by
  have hh : HasDerivAt (fun r => g (p.1 + r, p.2)) d (p.1 - p.1) := by
    rwa [sub_self]
  simpa [Function.comp_def] using hh.comp (h := fun t => t - p.1) p.1 ((hasDerivAt_id' p.1).sub_const p.1)

private theorem space_rate {g : Scalar} {p : Domain} {c d : ℝ} (hc : 0 < c)
    (hd : HasDerivAt (fun r => g (p.1, p.2 + c*r)) d 0) : SpaceAt g p (d/c) := by
  have hh : HasDerivAt (fun r => g (p.1, p.2 + c*r)) d ((p.2-p.2)/c) := by
    rwa [sub_self, zero_div]
  simpa [Function.comp_def, mul_div_cancel₀ _ hc.ne', ← div_eq_mul_inv] using
    hh.comp p.2 (((hasDerivAt_id' p.2).sub_const p.2).div_const c)

private theorem space_value {g : Scalar} {p : Domain} {d : ℝ}
    (hd : HasDerivAt (fun r => g (p.1, p.2 + (f p).c*r)) d 0) : E f g p = d := by
  have hc : 0 < (f p).c := Real.exp_pos _
  rw [E, spatial, (space_rate (g := g) (p := p) hc hd).deriv, mul_div_cancel₀ _ hc.ne']

variable {f p}

theorem rates (hf : SolutionAt f p) : Rates f p := by
  obtain ⟨hp, hl, du, eu, jd, je, he⟩ := hf
  have hc : 0 < (f p).c := Real.exp_pos _
  have dt (i : Fin 4) : TimeAt (fun q => (f q).U i) p (du i) :=
    time_rate (hasDerivAt_pi.mp jd.du i)
  have ds (i : Fin 4) : SpaceAt (fun q => (f q).U i) p (eu i / (f p).c) :=
    space_rate hc (hasDerivAt_pi.mp je.du i)
  have hh : TimeAt (fun q => (f q).μ) p (f p).M := time_rate jd.dmu
  have dl : TimeAt (fun q => (f q).l) p (N f p / 2 - 1) := time_rate hl
  have hd := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 jd.dz
  have hs := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 je.dz
  have hω := jd.twist
  have hω' := je.twist
  simp only [timeLine_zero, spaceLine_zero, Complex.imCLM_apply,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hd hs hω hω'
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, time_rate hd, time_rate hω,
    (ds 0).differentiableAt.hasDerivAt, (ds 1).differentiableAt.hasDerivAt,
    space_rate hc hs, space_rate hc hω'⟩
  · apply (dt 0).congr_deriv
    rw [errX, space_value f (g := Z f) (p := p) (hasDerivAt_pi.mp je.du 2), he]
    simp [J, F, X, Y, W, N]
    ring
  · apply (dt 1).congr_deriv
    rw [errY, space_value f (g := W f) (p := p) (hasDerivAt_pi.mp je.du 3), he]
    simp [J, F, X, Y, W, Z, N]
    ring
  · apply (dt 3).congr_deriv
    rw [space_value f (g := Y f) (p := p) (hasDerivAt_pi.mp je.du 1), he]
    simp [J, F, X, Y, W, Z, N]
    ring
  · apply (hh.const_mul 2).exp.congr_deriv
    simp only [Fields.M, dot, S, errN, X, Y, W, Z, N, Fields.N]
    ring
  · apply ((Real.hasDerivAt_exp p.1).mul dl.exp).congr_deriv
    simp only [C, Fields.c]
    ring

end Nonlinear.Joint
