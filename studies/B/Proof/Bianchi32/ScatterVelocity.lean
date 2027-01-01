module
public import Bianchi32.ScatterReflection
public import Bianchi32.ScatterEnvelope

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Reconstruction in the middle of a passage. The velocities and
every force term are controlled by the incident budget plus the
instantaneous difference of the two hyperbolic profiles. -/

variable {q p : State} {i : Wall} {d e : Data} {L H M B D V t A : ℝ}

theorem xy_lip (hq : Sector q) (hp : Sector p)
    (hf : |f i q - f i p| ≤ A) (hz : |z i q-z i p| ≤ A) :
    |q 0-p 0| ≤ 20*A ∧ |q 1-p 1| ≤ 20*A := by
  have ha := (abs_nonneg _).trans hf
  cases i with
  | frame1 | frame3 =>
    simp only [f,z,vel,ray,coord,abs_le] at hf hz ⊢
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hf,hz,ha]
  | curvature =>
    have hw : |width q-width p| ≤ 6*A := by
      have hh := (curve_denom hq).2
      have hh' := (curve_denom hp).2
      have hd := one_le_mul_of_one_le_of_one_le hh hh'
      have h1 := zero_lt_one.trans_le hh
      have h2 := zero_lt_one.trans_le hh'
      have he : (width q-width p)*((2-f .curvature q)*(2-f .curvature p)) =
          6*(f .curvature q-f .curvature p) := by
        rw [width_eq hq,width_eq hp]
        field_simp
        ring
      have hu := le_mul_of_one_le_right (abs_nonneg (width q-width p)) hd
      rw [←abs_of_pos (zero_lt_one.trans_le hd),←abs_mul,he,abs_mul,
        abs_of_pos (by norm_num : (0:ℝ)<6)] at hu
      exact hu.trans (mul_le_mul_of_nonneg_left hf (by norm_num))
    have hz' {q : State} (h : Sector q) : z .curvature q * width q = q 1-2 := by
      rw [z,mul_assoc,inv_mul_cancel₀ (width_pos h).ne',mul_one]
    have hn := product_error hz hw (scalar_bounds .curvature hq).2.2.2
      ((abs_of_pos (width_pos hp)).trans_le (widths hp).2)
    rw [hz' hq,hz' hp,sub_sub_sub_cancel_right] at hn
    simp only [width,add_sub_add_right_eq_sub] at hw
    exact ⟨hw.trans (by linarith only [ha]),hn.trans (by linarith only [ha])⟩

theorem velocity_lip (hx : |q 0-p 0| ≤ A) (hz : |q 1-p 1| ≤ A) (j : Wall) :
    |coord j (vel q) - coord j (vel p)| ≤ 3*A := by
  have ha := (abs_nonneg _).trans hx
  rw [abs_le] at hx hz
  cases j <;> simp only [coord,vel,ray,abs_le] <;> constructor <;> linarith only [hx,hz,ha]

def profile (d e : Data) (i : Wall) (t : ℝ) :=
  |Real.tanh (phase i (pt d t))-Real.tanh (phase i (pt e t))|

def spaceBudget (d e : Data) (i : Wall) (L B D V t : ℝ) :=
  3000000*B*(budget L D V+profile d e i t)

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem xy (ht : t ∈ Icc 0 M) :
    |pt d t 0-pt e t 0| ≤ spaceBudget d e i L B D V t ∧
    |pt d t 1-pt e t 1| ≤ spaceBudget d e i L B D V t := by
  have hD := h.pos L
  have hP : 0 ≤ profile d e i t := abs_nonneg _
  have h1 := mul_le_mul_of_nonneg_right w.inverse hD
  have h2 := mul_le_mul_of_nonneg_right w.inverse hP
  have hf : |f i (pt d t)-f i (pt e t)| ≤ 150000*B*(budget L D V+profile d e i t) := by
    rw [phase_velocity (sector d t) (w.amp_pos ht) (w.k_pos ht),
      phase_velocity (sector e t) (v.amp_pos ht) (v.k_pos ht)]
    refine (product_error (w.k_lip v h ht) (le_refl (profile d e i t))
      ((abs_of_pos (w.k_pos ht)).trans_le (k_bounds i (sector d t)).2) (tanh_abs _)).trans ?_
    linarith only [h1,h2,hD,hP]
  have hz : |z i (pt d t)-z i (pt e t)| ≤ 150000*B*(budget L D V+profile d e i t) := by
    exact (w.z_lip v h ht).trans (by linarith only [h1,h2,hD,hP])
  rw [show spaceBudget d e i L B D V t =
    20*(150000*B*(budget L D V+profile d e i t)) by unfold spaceBudget; ring]
  exact xy_lip (sector d t) (sector e t) hf hz

omit v in
theorem budget_remote (_ht : t ∈ Icc 0 M) :
    tiny H * (Real.exp (170*M)*D) ≤ spaceBudget d e i L B D V t := by
  have h' := w.toScale.reserve_bound (c := 1) (j := 0) (u := 1)
    (by norm_num) (by norm_num) (by decide) zero_le_one
    (one_le_pow₀ (by linarith only [w.toScale.horizon]))
  simp only [pow_zero,one_mul] at h'
  rw [←mul_assoc]
  have h1 := (mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le).trans w.remote
  refine (mul_le_mul_of_nonneg_right h1 h.D0).trans ((h.remote L).trans ?_)
  have ha : 0 ≤ profile d e i t := abs_nonneg _
  exact (le_add_of_nonneg_right ha).trans
    (le_mul_of_one_le_left (add_nonneg (h.pos L) ha) (by linarith only [w.inverse]))

end Window
end Bianchi32.Scatter
