module
public import Bianchi32.FreeCurve

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! First variations along arcs, obtained from the two-solution bounds by
taking a limit of difference quotients. The initial norm uses all three
logarithmic positions and the three physical components of the direction. -/

variable {f : ℝ → Data} {x : ℝ} {τ : ℝ → ℝ} {a : Face} {c L M B s : ℝ} {p : Scale}

def supWall (u : Wall → ℝ) := max (u .frame1) (max (u .frame3) (u .curvature))

def initialNorm (f : ℝ → Data) (x : ℝ) :=
  max (supWall fun i => |deriv (position f 0 i) x|) (supWall fun i => |deriv (velocity f 0 i) x|)

theorem initialNorm_le {D : ℝ} (h1 : ∀ i, |deriv (position f 0 i) x| ≤ D)
    (h2 : ∀ i, |deriv (velocity f 0 i) x| ≤ D) : initialNorm f x ≤ D := by
  simp only [initialNorm,supWall,max_le_iff]
  exact ⟨⟨h1 _,h1 _,h1 _⟩,h2 _,h2 _,h2 _⟩

theorem initialNorm_nonneg (f : ℝ → Data) (x : ℝ) : 0 ≤ initialNorm f x :=
  le_trans ((abs_nonneg _).trans (le_max_left _ _)) (le_max_left _ _)

theorem norm_limit (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) :
    Tendsto (fun y => gap (orbit (f y).val 0) (orbit (f x).val 0) / |y-x|)
      (𝓝[≠] x) (𝓝 (initialNorm f x)) := by
  have hp (i : Wall) := ((position_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt.tendsto_slope.abs
  have hv (i : Wall) := ((velocity_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt.tendsto_slope.abs
  have hh := ((hp .frame1).max ((hp .frame3).max (hp .curvature))).max
    ((hv .frame1).max ((hv .frame3).max (hv .curvature)))
  refine hh.congr' (.of_forall fun y => ?_)
  simp only [slope_def_field,abs_div,max_div_div_right (abs_nonneg (y-x)),position,velocity,
    gap,maxGap,coord,walls,Pi.zero_apply]

theorem derivative_bound {g : ℝ → ℝ} {C : ℝ} (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hg : ContDiffAt ℝ 1 g x)
    (hh : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ C * gap (orbit (f y).val 0) (orbit (f x).val 0)) :
    |deriv g x| ≤ C * initialNorm f x := by
  refine le_of_tendsto_of_tendsto
    ((hg.differentiableAt one_ne_zero).hasDerivAt.tendsto_slope.abs)
    ((norm_limit hf).const_mul C) ?_
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_field,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hy (abs_nonneg _)

namespace Travel
variable (h : Travel f x τ a c L M B) (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
include h hf

theorem time_deriv :
    |deriv τ x| ≤ 8*B*(1+M)*initialNorm f x := by
  refine derivative_bound hf (h.time_smooth hf) ?_
  obtain ⟨w,hw⟩ := h.self_of_nhds
  filter_upwards [h] with y hy
  obtain ⟨v,hv⟩ := hy
  rw [hw,hv]
  exact v.time_lip w (gap_le.mp le_rfl)

theorem delay_deriv :
    |deriv (fun y => τ y - a.ideal (f y) c) x| ≤
      22*rapid L M*B^2*(1+M)*initialNorm f x := by
  refine derivative_bound hf (h.delay_smooth hf) ?_
  obtain ⟨w,hw⟩ := h.self_of_nhds
  filter_upwards [h] with y hy
  obtain ⟨v,hv⟩ := hy
  rw [hw,hv]
  exact v.delay_lip w (gap_le.mp le_rfl)

theorem position_deriv (i : Wall) :
    |deriv (fun y => position f τ i y - coord i (prediction (f y) (a.ideal (f y) c))) x| ≤
      143*rapid L M*B^2*(1+M)*initialNorm f x := by
  refine derivative_bound hf (h.residual_smooth hf i) ?_
  obtain ⟨w,hw⟩ := h.self_of_nhds
  filter_upwards [h] with y hy
  obtain ⟨v,hv⟩ := hy
  unfold position
  rw [hw,hv]
  exact v.section_lip w (gap_le.mp le_rfl) i

theorem direction_deriv (i : Wall) :
    |deriv (fun y => dirErr (f y) (τ y) i) x| ≤
      9*rapid L M*B*(1+M)*initialNorm f x := by
  refine derivative_bound hf (h.direction_smooth hf i) ?_
  obtain ⟨w,hw⟩ := h.self_of_nhds
  filter_upwards [h] with y hy
  obtain ⟨v,hv⟩ := hy
  rw [hw,hv]
  exact v.dir_lip w (gap_le.mp le_rfl) i

end Travel
end Bianchi32.Free
