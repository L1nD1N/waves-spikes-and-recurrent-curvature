module
public import Repeated.Orbit
public import Repeated.Trace
public import Repeated.Liouville
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32
open scoped Matrix.Norms.Elementwise

/-! # Exact density along an arbitrary interior solution

We separate the real expansion, the change in frequency denominators,
and the two small powers of the tilt removed at the observation cuts. -/

def realWeight (x : Data) (t : ℝ) : ℝ :=
  let q := vi (orbit x t)
  Real.exp (2*Sclock x t) * (q.a/q.delta)^2

def twistRatio (q : VI) (k : ℝ) : ℂ :=
  (freq k - (q.N:ℂ)/2)/(freq k + (tilt q).toComplex.lam)

def weightAt (x : Data) (k t : ℝ) : ℂ :=
  (realWeight x t : ℂ) * twistRatio (vi (orbit x t)) k

def correction (q : VI) (k : ℝ) : ℂ :=
  let b := (pace q:ℂ) * (q.N:ℂ) * ((tilt q).M:ℂ);
  -(b/(freq k - (q.N:ℂ)/2)) - b/(freq k + (tilt q).toComplex.lam)

variable {x : Data} {k : ℝ}

theorem weight_ne (hx : x ∈ positiveData) (hk : k ≠ 0) (t : ℝ) :
    weightAt x k t ≠ 0 := by
  have h := interior hx t
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (div_ne_zero (E_ne _ hk) (D_ne _ hk))
  exact mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero _ (div_ne_zero h.a.ne' h.delta.ne'))

theorem realWeight_deriv (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (realWeight x)
      ((2*(vi (orbit x t)).N-2)*(vi (orbit x t)).d * realWeight x t) t := by
  have h := interior hx t
  apply ((((derivSclock x t).const_mul 2).exp).mul
    (((a_deriv t).div (delta_deriv t) h.delta.ne').pow 2)).congr_deriv
  simp only [realWeight, Pi.pow_apply, Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change _ * (2 * (2 * (vi (orbit x t)).S)) * _ + _ = _
  generalize vi (orbit x t) = q at *
  have he := h.delta.ne'
  rw [delta_prime]
  simp only [VI.prime, VI.N]
  field_simp
  ring

theorem twistRatio_deriv (hx : x ∈ positiveData) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => twistRatio (vi (orbit x s)) k)
      (correction (vi (orbit x t)) k * twistRatio (vi (orbit x t)) k) t := by
  have hn := (N_deriv hx t).ofReal_comp.div_const 2
  apply ((hn.const_sub (freq k)).div ((hn.sub_const 1).const_add (freq k))
    (D_ne (vi (orbit x t)) hk)).congr_deriv
  generalize vi (orbit x t) = q
  have he := E_ne q hk
  have hd := D_ne q hk
  change freq k + ((q.N:ℂ)/2-1) ≠ 0 at hd
  simp only [twistRatio, correction, Base.lam, Base.toComplex, tilt, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  generalize freq k - (q.N:ℂ)/2 = E at he ⊢
  generalize freq k + ((q.N:ℂ)/2-1) = D at hd ⊢
  field_simp

theorem trace_system {z : State} (h : Interior (vi z)) (hk : k ≠ 0) :
    (system k z).trace =
      (((2*(vi z).N-2)*(vi z).d : ℝ) : ℂ) + correction (vi z) k := by
  unfold system bg
  generalize vi z = q at *
  have hh : (tilt q).toComplex.h = 1 := by simp [Base.toComplex, tilt]
  have hc : (tilt q).toComplex.c ≠ 0 := Complex.ofReal_ne_zero.mpr h.c
  have he := (tilt q).toComplex_tilt h.e
  rw [Matrix.trace_smul, smul_eq_mul, generator_trace _ _ hh hc he (D_ne q hk)
    (E_ne q hk) h.constraint, M_cast]
  have hs : 1 - (tilt q).toComplex.e^2 = (q.delta : ℂ)/(q.d:ℂ)^2 := by
    simp [Base.e, Base.toComplex, tilt, VI.delta, div_pow]
    have hd := Complex.ofReal_ne_zero.mpr h.d.ne'
    field_simp
  rw [hs, mul_sub, mul_sub, ← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc]
  have hd := Complex.ofReal_ne_zero.mpr h.d.ne'
  have he' := Complex.ofReal_ne_zero.mpr h.delta.ne'
  have hmain : (pace q:ℂ) * (2*(tilt q).toComplex.N-2) / ((q.delta:ℂ)/(q.d:ℂ)^2) =
      (((2*q.N-2)*q.d : ℝ) : ℂ) := by
    simp only [pace, Base.toComplex, tilt, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.ofReal_div]
    field_simp
  rw [hmain]
  simp only [correction, show (tilt q).toComplex.N = (q.N:ℂ) from rfl]
  ring

theorem weight_deriv (hx : x ∈ positiveData) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (weightAt x k) ((evolution x k t).trace * weightAt x k t) t := by
  apply ((realWeight_deriv hx t).ofReal_comp.mul (twistRatio_deriv hx hk t)).congr_deriv
  rw [evolution, trace_system (interior hx t) hk, Complex.ofReal_mul]
  unfold weightAt
  ring

/-- Exact complex determinant in the four derivative coordinates. -/
theorem derivative_volume (hx : x ∈ positiveData) (hk : k ≠ 0) {F : ℝ → Mat}
    {s : ℝ} (initial : F s = 1)
    (ode : ∀ t, HasDerivAt F (evolution x k t * F t) t) (t : ℝ) :
    (F t).det = weightAt x k t / weightAt x k s := by
  let g (u : ℝ) := (F u).det / weightAt x k u
  have hd (u : ℝ) : HasDerivAt g 0 u := by
    apply ((det_deriv (ode u)).div (weight_deriv hx hk u) (weight_ne hx hk u)).congr_deriv
    ring
  have he := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t s
  simp only [g, initial, Matrix.det_one] at he
  rw [div_eq_iff (weight_ne hx hk t)] at he
  rw [he]
  ring

end Repeated
