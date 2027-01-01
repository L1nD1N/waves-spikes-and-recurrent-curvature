module
public import Repeated.Base
public import Bianchi32.JacBase

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32
open scoped Topology

/-! A single group coordinate, valid throughout the orbit. -/

abbrev Data := BianchiAttractor.Vec

def vi (z : State) : VI := ⟨z 0, 2-z 1, z 2, z 3, z 4, z 5⟩
def tilt (q : VI) : Base ℝ := ⟨q.U, q.a / q.d, 1, q.N⟩
def bg (z : State) : Base ℂ := (tilt (vi z)).toComplex
def pace (q : VI) : ℝ := q.delta / q.d
def system (k : ℝ) (z : State) : Mat :=
  (pace (vi z) : ℂ) • generator (bg z) (freq k)
def evolution (x : Data) (k : ℝ) (t : ℝ) := system k (orbit x t)

structure Interior (q : VI) : Prop where
  G : q.G = 0
  J : q.momentum = 0
  r : 0 < q.r
  a : 0 < q.a

theorem interior {x : Data} (hx : x ∈ positiveData) (t : ℝ) :
    Interior (vi (orbit x t)) := by
  have h : Sector (orbit x 0) := by
    rw [orbit_zero]
    exact ⟨(stateOf_space x).1,(stateOf_space x).2,mul_pos (weight_pos x) hx⟩
  obtain ⟨⟨hg,hj⟩,ha,hr⟩ := (orbit_path x).sector h t
  refine ⟨?_,?_,hr,ha⟩
  · simpa only [vi, VI.G, VI.z, sub_sub_cancel, gauss] using hg
  · simpa only [vi, VI.momentum, codazzi, add_comm] using hj

namespace Interior
variable {q : VI} (h : Interior q)
include h

theorem d : 0 < q.d := (q.timelike h.G h.J h.r.ne').1
theorem delta : 0 < q.delta := (q.timelike h.G h.J h.r.ne').2
theorem c : (tilt q).c ≠ 0 := (div_pos h.a h.d).ne'
theorem tilt_eq : q.base (q.a/q.d) = tilt q := by
  have hd := h.d.ne'
  have ha := h.a.ne'
  simp only [VI.base, tilt]
  rw [mul_div_cancel₀ _ hd, div_self ha]

theorem e : 1 - (tilt q).e^2 ≠ 0 := by
  rw [← h.tilt_eq, q.tilt_sq (c := q.a/q.d) h.c h.d.ne']
  exact div_ne_zero h.delta.ne' (pow_ne_zero _ h.d.ne')

theorem constraint : (tilt q).toComplex.constraint = 0 := by
  rw [Base.toComplex_constraint, ← h.tilt_eq, (q.on_shell (c := q.a/q.d) h.c h.G h.J h.r.ne').1,
    Complex.ofReal_zero]

theorem strength : q.Ndot = 2*q.N*(tilt q).M := by
  rw [← h.tilt_eq]
  exact (q.on_shell (c := q.a/q.d) h.c h.G h.J h.r.ne').2.2.2.1

end Interior

theorem M_cast (q : VI) : (tilt q).toComplex.M = ((tilt q).M : ℂ) := by
  simp [Base.toComplex, Base.M, dot]

theorem D_ne (q : VI) {k : ℝ} (hk : k ≠ 0) :
    freq k + (tilt q).toComplex.lam ≠ 0 := by
  simpa only [Base.denom, show (tilt q).toComplex.h = 1 by simp [Base.toComplex, tilt],
    one_mul] using (tilt q).denom_ne k hk

theorem E_ne (q : VI) {k : ℝ} (hk : k ≠ 0) :
    freq k - (q.N : ℂ)/2 ≠ 0 := by
  intro h
  exact hk (by simpa [freq, div_eq_mul_inv] using congrArg Complex.im h)

theorem freq_ne {k : ℝ} (hk : k ≠ 0) : freq k ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero

theorem delta_prime (q : VI) :
    q.deltaPrime = 4*q.S*q.delta - 12*q.d*q.r^2 := by
  unfold VI.deltaPrime VI.prime VI.delta
  ring

theorem a_deriv {x : Data} (t : ℝ) :
    HasDerivAt (fun s => (vi (orbit x s)).a) (vi (orbit x t)).prime.a t := by
  convert! (orbit_path x).at_i t 5 using 1
  simp only [field, vi, VI.prime, VI.S, radial]
  change (_ - _)*_ = (-2+2*radial (orbit x t)+orbit x t 1)*orbit x t 5
  unfold radial
  ring

theorem d_deriv {x : Data} (t : ℝ) :
    HasDerivAt (fun s => (vi (orbit x s)).d) (vi (orbit x t)).prime.d t := by
  convert! ((orbit_path x).at_i t 1).const_sub 2 using 1
  simp [field, vi, VI.prime, VI.S, radial]
  ring

theorem r_deriv {x : Data} (t : ℝ) :
    HasDerivAt (fun s => (vi (orbit x s)).r) (vi (orbit x t)).prime.r t := by
  convert! (orbit_path x).at_i t 2 using 1
  simp [field, vi, VI.prime, VI.S, VI.z, radial]

theorem delta_deriv {x : Data} (t : ℝ) :
    HasDerivAt (fun s => (vi (orbit x s)).delta) (vi (orbit x t)).deltaPrime t := by
  convert! ((d_deriv (x := x) t).pow 2).sub ((a_deriv (x := x) t).pow 2) using 1
  simp [VI.deltaPrime]
  ring

theorem N_deriv {x : Data} (hx : x ∈ positiveData) (t : ℝ) :
    HasDerivAt (fun s => (vi (orbit x s)).N)
      (pace (vi (orbit x t)) * (2*(vi (orbit x t)).N*(tilt (vi (orbit x t))).M)) t := by
  have h := interior hx t
  rw [← h.strength]
  convert! (((r_deriv (x := x) t).pow 2).const_mul 12).div
    (delta_deriv t) h.delta.ne' using 1
  simp only [Pi.pow_apply]
  generalize vi (orbit x t) = q at *
  have hd := h.d.ne'
  have he := h.delta.ne'
  simp only [VI.Ndot, pace, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp

end Repeated
