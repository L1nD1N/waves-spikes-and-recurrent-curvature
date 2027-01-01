module
public import Bianchi32.FreeStable

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Restricting the free-flight maps to a smooth family of actual data.
All assumptions about the window and the times are local in the parameter. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Data} {x : E} {τ : E → ℝ} {a : Face} {c L M B s : ℝ} {p : Scale}

def position (f : E → Data) (τ : E → ℝ) (i : Wall) (y : E) :=
  coord i (walls (orbit (f y).val (τ y)))
def velocity (f : E → Data) (τ : E → ℝ) (i : Wall) (y : E) :=
  coord i (vel (orbit (f y).val (τ y)))

def Travel (f : E → Data) (x : E) (τ : E → ℝ) (a : Face) (c L M B : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ w : Window (f y) a c L M B, τ y = w.time

def Stops (f : E → Data) (x : E) (τ : E → ℝ) (p : Scale) (a : Face) (c s : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∃ w : Stable p (f y) a c s, τ y = w.time

theorem position_smooth (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (ht : ContDiffAt ℝ 1 τ x) (i : Wall) : ContDiffAt ℝ 1 (position f τ i) x :=
  (log_smooth (f x) (τ x) i).comp (f := fun y => ((f y).val,τ y)) x (hf.prodMk ht)

theorem velocity_smooth (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (ht : ContDiffAt ℝ 1 τ x) (i : Wall) : ContDiffAt ℝ 1 (velocity f τ i) x :=
  (vel_smooth (f x) (τ x) i).comp (f := fun y => ((f y).val,τ y)) x (hf.prodMk ht)

theorem Window.ideal_smooth (w : Window (f x) a c L M B)
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) :
    ContDiffAt ℝ 1 (fun y => a.ideal (f y) c) x := by
  have hc : ContDiffAt ℝ 1 (fun y => a.level (f y) 0) x :=
    (a.contDiffAt (f x) 0).comp (f := fun y => ((f y).val,(0:ℝ))) x (hf.prodMk contDiffAt_const)
  have hs : ContDiffAt ℝ 1 (fun y => a.slope (f y)) x := by
    cases a with
    | incoming i => exact (velocity_smooth hf (τ := fun _ => 0) contDiffAt_const i).neg
    | horizontal =>
      have hv := velocity_smooth hf (τ := fun _ => 0) contDiffAt_const
      exact (((hv .frame1).add (contDiffAt_const.mul (hv .frame3))).div_const 3).add
        ((hv .curvature).div_const 2)
  exact (contDiffAt_const.sub hc).div hs w.slope_pos.ne'

theorem Stops.travel (h : Stops f x τ p a c s) (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) :
    Travel f x τ a c (p.L/2) (a.ideal (f x) c+3/4) p.B := by
  obtain ⟨w,_⟩ := h.self_of_nhds
  have hh : ∀ᶠ y in 𝓝 x, a.ideal (f y) c ∈ Ioo (a.ideal (f x) c-1/4) (a.ideal (f x) c+1/4) :=
    (w.window.ideal_smooth hf).continuousAt (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h,hh] with y hy hh'
  obtain ⟨v,hv⟩ := hy
  have hm : a.ideal (f x) c+3/4 ∈ Icc (a.ideal (f y) c + 1/2) (a.ideal (f y) c + 1) :=
    ⟨by linarith only [hh'.2],by linarith only [hh'.1]⟩
  exact ⟨v.windows _ hm,hv.trans (v.time_eq _)⟩

namespace Travel

variable (h : Travel f x τ a c L M B) (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
include h hf

theorem time_smooth : ContDiffAt ℝ 1 τ x := by
  obtain ⟨w,_⟩ := h.self_of_nhds
  obtain ⟨u,hu,_,he⟩ := w.local_time
  refine (hu.comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [h,hf.continuousAt.eventually he] with y hy hy'
  obtain ⟨v,hv⟩ := hy
  exact hv.trans (hy' (f y) rfl v).symm

theorem state_smooth : ContDiffAt ℝ 1 (fun y => orbit (f y).val (τ y)) x :=
  contDiff_orbit_joint.contDiffAt.comp (f := fun y => ((f y).val,τ y)) x (hf.prodMk (h.time_smooth hf))

theorem flow_smooth : ContDiffAt ℝ 1 (fun y => flow (τ y) (f y).val) x :=
  contDiff_flow_joint.contDiffAt.comp (f := fun y => ((f y).val,τ y)) x (hf.prodMk (h.time_smooth hf))

theorem ideal_smooth : ContDiffAt ℝ 1 (fun y => a.ideal (f y) c) x := by
  obtain ⟨w,_⟩ := h.self_of_nhds
  exact w.ideal_smooth hf

theorem delay_smooth : ContDiffAt ℝ 1 (fun y => τ y - a.ideal (f y) c) x :=
  (h.time_smooth hf).sub (h.ideal_smooth hf)

theorem residual_smooth (i : Wall) :
    ContDiffAt ℝ 1 (fun y => position f τ i y
      - coord i (prediction (f y) (a.ideal (f y) c))) x := by
  simp only [predict]
  exact (position_smooth hf (h.time_smooth hf) i).sub
    ((position_smooth hf (τ := fun _ => 0) contDiffAt_const i).add
      ((h.ideal_smooth hf).mul (velocity_smooth hf (τ := fun _ => 0) contDiffAt_const i)))

theorem direction_smooth (i : Wall) :
    ContDiffAt ℝ 1 (fun y => dirErr (f y) (τ y) i) x :=
  (velocity_smooth hf (h.time_smooth hf) i).sub
    (velocity_smooth hf (τ := fun _ => 0) contDiffAt_const i)

end Travel
end Bianchi32.Free
