module
public import Bianchi32.FreeDuration
public import Bianchi32.FlightBounds

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! A rough global pair estimate. It is used only on terms carrying a
remote exponential. The logarithmic coordinates remove the dependence on
the smaller of the two signed components, including at a change of sheet. -/

variable {q p : State} {d e : Data} {D M t : ℝ}

theorem floor (h : Sector q) : Above 0 (walls q) := by
  obtain ⟨hm,hu,hv⟩ := walls_nonneg h.1 h.2.2 h.2.1
  intro i
  cases i
  · exact hm
  · exact hu
  · exact hv

theorem coords (hc : Close D q p) : |q 0-p 0| ≤ D ∧ |q 1-p 1| ≤ D := by
  have hm := abs_le.mp (hc.dir .frame1)
  have hu := abs_le.mp (hc.dir .frame3)
  simp only [vel,coord,ray,abs_le] at hm hu ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

def pack (q : State) : State :=
  ![(walls q).m,(walls q).u,(walls q).v,(vel q).m,(vel q).u,(vel q).v]

def speed (q : State) : State :=
  ![(vel q).m+(drift q).m,(vel q).u+(drift q).u,(vel q).v+(drift q).v,
    (accel q).m,(accel q).u,(accel q).v]

theorem pack_deriv (d : Data) (s : ℝ) :
    HasDerivAt (fun t => pack (orbit d.val t)) (speed (orbit d.val s)) s := by
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact Free.wall_deriv .frame1 d s
  · exact Free.wall_deriv .frame3 d s
  · exact Free.wall_deriv .curvature d s
  · exact Free.vel_deriv .frame1 d s
  · exact Free.vel_deriv .frame3 d s
  · exact Free.vel_deriv .curvature d s

theorem pack_norm (hc : Close D q p) : ‖pack q - pack p‖ ≤ D := by
  rw [pi_norm_le_iff_of_nonneg hc.nonneg]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hc.pos .frame1
  · exact hc.pos .frame3
  · exact hc.pos .curvature
  · exact hc.dir .frame1
  · exact hc.dir .frame3
  · exact hc.dir .curvature

theorem close_norm (h : ‖pack q - pack p‖ ≤ D) : Close D q p := by
  have hh (i : Fin 6) := (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mp h i
  simp only [Real.norm_eq_abs] at hh
  constructor
  · intro i
    cases i
    · exact hh 0
    · exact hh 1
    · exact hh 2
  · intro i
    cases i
    · exact hh 3
    · exact hh 4
    · exact hh 5

theorem speed_bound (hq : Sector q) (hp : Sector p) (hc : Close D q p) :
    ‖speed q - speed p‖ ≤ 170 * D := by
  have hn := hc.nonneg
  have ha (i : Wall) : |coord i (accel q)-coord i (accel p)| ≤ 170*D := by
    simpa [tiny] using accel_lip le_rfl hq hp (floor hq) (floor hp) hc i
  have hb (i : Wall) :
      |coord i (vel q)+coord i (drift q)-(coord i (vel p)+coord i (drift p))| ≤ 170*D := by
    have hh := drift_lip le_rfl hq hp (floor hq) (floor hp) hc i
    simp [tiny] at hh
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [hn,hh,hc.dir i])
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hb .frame1
  · exact hb .frame3
  · exact hb .curvature
  · exact ha .frame1
  · exact ha .frame3
  · exact ha .curvature

theorem rough (hc : Close D (orbit d.val 0) (orbit e.val 0)) :
    Together d e M (Real.exp (170*M)*D) := by
  let f := fun t => pack (orbit d.val t) - pack (orbit e.val t)
  let g := fun t => speed (orbit d.val t) - speed (orbit e.val t)
  have hd : ∀ s, HasDerivAt f (g s) s := fun s => (pack_deriv d s).sub (pack_deriv e s)
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (b := M) (K := 170) (ε := 0)
    (show ContinuousOn f (Icc 0 M) from fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (pack_norm hc)
    (fun s _ => by
      rw [add_zero]
      exact speed_bound (sector d s) (sector e s) (close_norm le_rfl))
  intro s hs
  have h := hh s hs
  rw [gronwallBound_ε0,sub_zero,mul_comm D] at h
  exact close_norm (h.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith only [hs.2])) hc.nonneg))

end Bianchi32.Scatter
