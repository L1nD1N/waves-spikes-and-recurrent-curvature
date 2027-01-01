module

public import Transition.Areal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Areal

open Real

/-! # Isenberg–Weaver correspondence at the level of second jets

The residuals e6 through e12 are the left side minus the right side of
Isenberg–Weaver §2, equations (6)–(12), arXiv:gr-qc/0304019v3.
The variable a is the positive square root of α. This file allows K = 0.
The two wave equations are tested after the lapse equation, so their
off-shell residuals include the lapse defect. -/

structure IWJet where
  R : ℝ
  a : ℝ
  αR : ℝ
  αx : ℝ
  β : ℝ
  βR : ℝ
  βx : ℝ
  U : ℝ
  UR : ℝ
  Ux : ℝ
  URR : ℝ
  Uxx : ℝ
  A : ℝ
  AR : ℝ
  Ax : ℝ
  ARR : ℝ
  Axx : ℝ
  GR : ℝ
  HR : ℝ
  K : ℝ

namespace IWJet

variable (j : IWJet)

def α := j.a^2
def energy := j.UR^2 / j.a + j.a * j.Ux^2 +
  exp (4*j.U) / (4*j.R^2) * (j.AR^2 / j.a + j.a * j.Ax^2)

def e6 := j.βR - (j.a*j.R*j.energy - exp (2*j.β)*j.K^2/(4*j.R^3))
def e7 := j.βx - 2*j.R*(j.UR*j.Ux + exp (4*j.U)/(4*j.R^2)*j.AR*j.Ax)
def e8 := j.αR + j.α * exp (2*j.β)*j.K^2/j.R^3
def e9 := j.URR - j.α*j.Uxx -
  (-j.UR/j.R + j.αR*j.UR/(2*j.α) + j.αx*j.Ux/2 +
    exp (4*j.U)/(2*j.R^2)*(j.AR^2 - j.α*j.Ax^2))
def e10 := j.ARR - j.α*j.Axx -
  (j.AR/j.R + j.αR*j.AR/(2*j.α) + j.αx*j.Ax/2 -
    4*j.AR*j.UR + 4*j.α*j.Ax*j.Ux)
def e11 := j.GR + j.A*j.HR
def e12 := j.HR - exp (2*j.β)*j.K/(j.a*j.R^3)

def Vacuum : Prop :=
  j.e6 = 0 ∧ j.e7 = 0 ∧ j.e8 = 0 ∧ j.e9 = 0 ∧ j.e10 = 0 ∧ j.e11 = 0 ∧ j.e12 = 0

end IWJet

/-- Scalar values and ordinary coordinate derivatives in s = -log R and x = θ. -/
structure LogJet where
  s : ℝ
  c : ℝ
  cs : ℝ
  cx : ℝ
  β : ℝ
  βs : ℝ
  βx : ℝ
  P : ℝ
  Ps : ℝ
  Px : ℝ
  Pss : ℝ
  Pxx : ℝ
  Q : ℝ
  Qs : ℝ
  Qx : ℝ
  Qss : ℝ
  Qxx : ℝ
  Gs : ℝ
  Hs : ℝ
  K : ℝ

namespace LogJet

variable (j : LogJet)

def R := exp (-j.s)
def N := exp (2*j.β)*j.K^2 / j.R^2
def X := j.Ps - 1
def Y := exp j.P * j.Qs
def Z := j.c * j.Px
def W := exp j.P * (j.c * j.Qx)
def DX := j.Pss
def DY := exp j.P * (j.Ps * j.Qs + j.Qss)
def EZ := j.c * (j.cx * j.Px + j.c * j.Pxx)
def EW := j.c * (exp j.P * j.Px * (j.c*j.Qx) +
  exp j.P * (j.cx*j.Qx + j.c*j.Qxx))

/-- The area derivatives use ∂R = -∂s/R and ∂R² = (∂s²+∂s)/R². -/
def iw : IWJet where
  R := j.R
  a := j.c / j.R
  αR := -2*j.c*(j.cs+j.c)/j.R^3
  αx := 2*j.c*j.cx/j.R^2
  β := j.β
  βR := -j.βs/j.R
  βx := j.βx
  U := (j.P-j.s)/2
  UR := -j.X/(2*j.R)
  Ux := j.Px/2
  URR := (j.Pss+j.X)/(2*j.R^2)
  Uxx := j.Pxx/2
  A := j.Q
  AR := -j.Qs/j.R
  Ax := j.Qx
  ARR := (j.Qss+j.Qs)/j.R^2
  Axx := j.Qxx
  GR := -j.Gs/j.R
  HR := -j.Hs/j.R
  K := j.K

def beta := j.βs + (j.X^2+j.Y^2+j.Z^2+j.W^2)/4 - j.N/4
def momentum := j.c*j.βx + (j.X*j.Z+j.Y*j.W)/2
def speed := j.cs - (j.N/2-1)*j.c
def waveP := j.DX - (j.EZ+j.N/2*j.X+j.Y^2-j.W^2)
def waveQ := j.DY - (j.EW+(j.N/2-1-j.X)*j.Y+j.Z*j.W)
def shiftG := j.Gs + j.Q*j.Hs
def shiftH := j.Hs + exp (2*j.β)*j.K/(j.c*j.R)

def Normalized : Prop := j.beta = 0 ∧ j.momentum = 0 ∧ j.speed = 0 ∧
  j.waveP = 0 ∧ j.waveQ = 0 ∧ j.shiftG = 0 ∧ j.shiftH = 0

theorem R_pos : 0 < j.R := exp_pos _

theorem exp4U : exp (4*((j.P-j.s)/2)) = (exp j.P)^2 * j.R^2 := by
  rw [show 4*((j.P-j.s)/2) = (j.P+j.P)+(-j.s+-j.s) by ring, exp_add,
    exp_add, exp_add, sq, sq]
  rfl

theorem beta_scale (hc : 0 < j.c) : -j.R * j.iw.e6 = j.beta := by
  have hr := j.R_pos
  simp only [IWJet.e6, IWJet.energy, iw, beta, Y, Z, W, N, j.exp4U]
  field_simp
  ring

theorem momentum_scale : j.c * j.iw.e7 = j.momentum := by
  have hr := j.R_pos
  simp only [IWJet.e7, iw, momentum, Y, Z, W, j.exp4U]
  field_simp
  ring

theorem speed_scale (hc : 0 < j.c) : -(j.R^3)/(2*j.c) * j.iw.e8 = j.speed := by
  have hr := j.R_pos
  simp only [IWJet.e8, IWJet.α, iw, speed, N]
  field_simp
  ring

theorem waveP_scale (hc : 0 < j.c) :
    2*j.R^2 * j.iw.e9 = j.waveP - (j.speed/j.c)*j.X := by
  have hr := j.R_pos
  simp only [IWJet.e9, IWJet.α, iw, waveP, DX, EZ, speed, Y, W, N, j.exp4U]
  field_simp
  ring

theorem waveQ_scale (hc : 0 < j.c) :
    j.R^2*exp j.P * j.iw.e10 = j.waveQ - (j.speed/j.c)*j.Y := by
  have hr := j.R_pos
  simp only [IWJet.e10, IWJet.α, iw, waveQ, DY, EW, speed, X, Y, Z, W, N]
  field_simp
  ring

theorem shiftG_scale : -j.R * j.iw.e11 = j.shiftG := by
  have hr := j.R_pos
  simp only [IWJet.e11, iw, shiftG]
  field_simp
  ring

theorem shiftH_scale (hc : 0 < j.c) : -j.R * j.iw.e12 = j.shiftH := by
  have hr := j.R_pos
  simp only [IWJet.e12, iw, shiftH]
  field_simp
  ring

private theorem scaled {r a b : ℝ} (hr : r ≠ 0) (h : r * a = b) : a = 0 ↔ b = 0 := by
  rw [← h, mul_eq_zero_iff_left hr]

/-- Equivalence, including both auxiliary shift quadratures, for either sign of K. -/
theorem vacuum_iff (hc : 0 < j.c) : j.iw.Vacuum ↔ j.Normalized := by
  have hr := j.R_pos
  have h6 := scaled (neg_ne_zero.mpr hr.ne') (j.beta_scale hc)
  have h7 := scaled hc.ne' j.momentum_scale
  have h8 := scaled (div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hr.ne')) (by positivity)) (j.speed_scale hc)
  have h9 := scaled (by positivity) (j.waveP_scale hc)
  have h10 := scaled (by positivity) (j.waveQ_scale hc)
  have h11 := scaled (neg_ne_zero.mpr hr.ne') j.shiftG_scale
  have h12 := scaled (neg_ne_zero.mpr hr.ne') (j.shiftH_scale hc)
  rw [IWJet.Vacuum, Normalized, h6, h7, h8, h9, h10, h11, h12]
  by_cases hs : j.speed = 0 <;> simp [hs]

/-- Logarithmic twist normalization, for the nonzero-twist chart only. -/
theorem N_eq (hK : j.K ≠ 0) :
    j.N = exp (2 * (log |j.K| + j.β + j.s)) := by
  rw [N, R, exp_neg, inv_pow, div_inv_eq_mul, mul_add, mul_add, exp_add,
    exp_add, two_mul (log _), exp_add, exp_log (abs_pos.mpr hK),
    ← sq, sq_abs, two_mul j.s, exp_add]
  ring

end LogJet

end Transition.Areal

