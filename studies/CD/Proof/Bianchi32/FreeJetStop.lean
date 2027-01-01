module
public import Bianchi32.FreeJetBase

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Exact identities on the stopping section and on smooth arcs undergoing
a flight. The time and its derivative are those of the actual trajectory. -/

variable {f : ℝ → Data} {x : ℝ} {τ : ℝ → ℝ} {a : Free.Face} {c s : ℝ}

theorem jet_normal (hf : Smooth f x) (a : Free.Face) :
    HasDerivAt (fun y => a.normal (jet f y).Y) (a.normal (jet f x).U) x := by
  have hp (i : Wall) : HasDerivAt (fun y => coord i (jet f y).Y) (coord i (jet f x).U) x := by
    rw [jet_pos]
    exact ((Free.position_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
      one_ne_zero).hasDerivAt
  cases a with
  | incoming i => exact (hp i).neg
  | horizontal =>
    exact (((hp .frame1).add ((hp .frame3).const_mul 2)).div_const 3).add
      ((hp .curvature).div_const 2)

variable (p : Plan) (h : Free.Stops f x τ p.scale a c s) (hs : s ≤ p.scale.H) (hf : Smooth f x)
include h

theorem free_near :
    ∀ᶠ y in 𝓝 x, a.normal (jet (shift f τ) y).Y = c := by
  filter_upwards [h] with y hy
  obtain ⟨w,hw⟩ := hy
  simp only [jet,shift,run_advance,add_zero,hw]
  exact w.hit

theorem free_end :
    Free.Above (p.w/2) (jet (shift f τ) x).Y := by
  obtain ⟨w,hw⟩ := h.self_of_nhds
  simp only [jet,shift,run_advance,add_zero,hw]
  exact w.within _ ⟨w.time_pos.le,le_rfl⟩

theorem free_time (hs : s ≤ p.scale.H) :
    |τ x| ≤ 10*p.T := by
  obtain ⟨w,hw⟩ := h.self_of_nhds
  rw [hw,abs_of_pos w.time_pos]
  have hu : w.time ≤ 2*(2*p.T)+2 := w.window.time_mem.2.trans (w.horizon hs)
  linarith only [hu,p.T1]

theorem free_physical (hs : s ≤ p.scale.H) (i : Wall) :
    |Free.posErr (f x) (τ x) i| ≤ p.scale.err ∧
    |Free.dirErr (f x) (τ x) i| ≤ p.scale.err := by
  obtain ⟨w,hw⟩ := h.self_of_nhds
  rw [hw]
  have hw' := Free.wall_error w.time_pos.le w.within i
  exact ⟨hw'.trans ((Free.error_le _ w.time_pos.le).trans
    (p.scale.err_le w.time_pos.le (w.window.time_mem.2.trans (w.horizon hs)))),w.dir_error hs i⟩

include hf

theorem free_smooth : Smooth (shift f τ) x := (h.travel hf).flow_smooth hf

theorem free_face : a.normal (jet (shift f τ) x).U = 0 :=
  (jet_normal (free_smooth p h hf) a).unique
    ((hasDerivAt_const x c).congr_of_eventuallyEq (free_near p h))

theorem free_coord (i : Wall) :
    coord i (jet (shift f τ) x).U =
      coord i (jet f x).U + (deriv τ x * Free.velocity f 0 i x +
        τ x * deriv (Free.velocity f 0 i) x) + deriv (fun y => Free.posErr (f y) (τ y) i) x := by
  have ht := ((h.travel hf).time_smooth hf).differentiableAt one_ne_zero
  have hy := ((Free.position_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt
  have hz := ((Free.position_smooth hf ((h.travel hf).time_smooth hf) i).differentiableAt
    one_ne_zero).hasDerivAt
  have hv := ((Free.velocity_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt
  have he : deriv (fun y => Free.posErr (f y) (τ y) i) x =
      deriv (Free.position f τ i) x - (deriv (Free.position f 0 i) x +
        (deriv τ x * Free.velocity f 0 i x + τ x * deriv (Free.velocity f 0 i) x)) := by
    simp only [Free.posErr,Free.predict]
    exact (hz.sub (hy.add (ht.hasDerivAt.mul hv))).deriv
  rw [shift_U,jet_pos,he]
  ring

theorem free_tangent (i : Wall) :
    deriv (Free.velocity (shift f τ) 0 i) x - deriv (Free.velocity f 0 i) x =
      deriv (fun y => Free.dirErr (f y) (τ y) i) x := by
  rw [shift_vel]
  have hv (r : ℝ → ℝ) (hr : ContDiffAt ℝ 1 r x) :=
    ((Free.velocity_smooth hf hr i).differentiableAt one_ne_zero).hasDerivAt
  exact ((hv τ ((h.travel hf).time_smooth hf)).sub (hv 0 contDiffAt_const)).deriv.symm

end Bianchi32.Quant
