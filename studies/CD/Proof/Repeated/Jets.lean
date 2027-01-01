module

public import Repeated.Orbit
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

noncomputable section

namespace Repeated

open Transition.Tilt BianchiZero BianchiPast BianchiAttractor

/-! Jets of the tilted background in past Hubble time. -/

def state (x : Data) (t : ℝ) := bg (orbit x t)
def speed (x : Data) (t : ℝ) : ℂ := (pace (vi (orbit x t)) : ℂ)

theorem state_h (x : Data) (t : ℝ) : (state x t).h = 1 := by
  simp [state, bg, Base.toComplex, tilt]

variable {x : Data}

theorem state_Z (hx : x ∈ positiveData) (t : ℝ) :
    (state x t).U 2 + (state x t).e * ((state x t).U 0 + 4) = 0 := by
  have h := interior hx t
  unfold state bg
  generalize vi (orbit x t) = q at *
  have H := q.shear_tilt (c := q.a / q.d) h.c h.d.ne' h.delta.ne'
  rw [h.tilt_eq] at H
  simpa [Base.e, Base.toComplex, tilt] using congrArg Complex.ofReal H

theorem state_N (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => (state x s).N)
      (speed x t * (2 * (state x t).N * (state x t).M)) t := by
  apply (N_deriv hx t).ofReal_comp.congr_deriv
  simp only [state, bg, speed, M_cast, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

theorem state_c (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => (state x s).c)
      (speed x t * ((state x t).lam * (state x t).c)) t := by
  have h := interior hx t
  apply ((a_deriv t).div (d_deriv t) h.d.ne').ofReal_comp.congr_deriv
  unfold state speed bg
  generalize vi (orbit x t) = q at *
  have hd := h.d.ne'
  have he := h.delta.ne'
  simp only [Base.lam, Base.toComplex, tilt]
  norm_cast
  simp only [VI.prime, pace, VI.N]
  field_simp
  unfold VI.delta
  ring

private theorem num_deriv (x : Data) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => (vi (orbit x s)).num i) ((vi (orbit x t)).numPrime i) t := by
  have hX : HasDerivAt (fun s => (vi (orbit x s)).x) (vi (orbit x t)).prime.x t :=
    (orbit_path x).at_i t 0
  have hb : HasDerivAt (fun s => (vi (orbit x s)).b) (vi (orbit x t)).prime.b t := by
    convert! (orbit_path x).at_i t 3 using 1
    simp [field, vi, VI.prime, VI.S, VI.z, radial]
  have hn : HasDerivAt (fun s => (vi (orbit x s)).n) (vi (orbit x t)).prime.n t :=
    (orbit_path x).at_i t 4
  have hd := d_deriv (x := x) t
  have ha := a_deriv (x := x) t
  fin_cases i
  · apply ((hd.neg.mul (hX.const_add 1)).add ((ha.pow 2).const_mul 2)).congr_deriv
    simp [VI.numPrime]
    ring
  · apply (((hd.mul hb).sub (ha.mul hn)).const_mul VI.rho).congr_deriv
    simp [VI.numPrime]
    left
    ring
  · apply (ha.mul ((hX.const_add 1).sub (hd.const_mul 2))).congr_deriv
    simp [VI.numPrime]
  · apply (((hd.mul hn).sub (ha.mul hb)).const_mul VI.rho).congr_deriv
    simp [VI.numPrime]
    left
    ring

private theorem U_deriv (hx : x ∈ positiveData) (t : ℝ) (i : Fin 4) :
    HasDerivAt (fun s => (vi (orbit x s)).U i)
      (pace (vi (orbit x t)) * (tilt (vi (orbit x t))).B i) t := by
  have h := interior hx t
  apply (((num_deriv x t i).const_mul 2).div (delta_deriv t) h.delta.ne').congr_deriv
  generalize vi (orbit x t) = q at *
  have hd := h.d.ne'
  have he := h.delta.ne'
  rw [← h.tilt_eq, ← (q.on_shell (c := q.a / q.d) h.c h.G h.J h.r.ne').2.2.1]
  unfold VI.Udot pace
  field_simp

private theorem B_cast (a : Base ℝ) (i : Fin 4) : a.toComplex.B i = (a.B i : ℂ) := by
  fin_cases i <;> simp [Base.B, Base.toComplex, Base.e, unmix, Transition.Tilt.mix, J, F]

theorem state_U (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => (state x s).U) (speed x t • (state x t).B) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  apply (U_deriv hx t i).ofReal_comp.congr_deriv
  simp only [Pi.smul_apply, smul_eq_mul, state, bg, speed, B_cast, Complex.ofReal_mul]

end Repeated
