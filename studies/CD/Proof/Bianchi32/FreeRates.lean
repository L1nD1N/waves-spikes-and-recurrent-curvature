module
public import Bianchi32.FreeScaled

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Scale-sharp derivative estimates for true arrival times and the
residuals measured relative to free travel for the same duration. -/

variable {f : ℝ → Data} {x : ℝ} {τ : ℝ → ℝ} {a : Face} {c s D : ℝ} {p : Scale}

def scaledNorm (p : Scale) (f : ℝ → Data) (x : ℝ) :=
  max ((supWall fun i => |deriv (position f 0 i) x|) / p.H) (supWall fun i => |deriv (velocity f 0 i) x|)

theorem scaledNorm_le (h1 : ∀ i, |deriv (position f 0 i) x| ≤ p.H*D)
    (h2 : ∀ i, |deriv (velocity f 0 i) x| ≤ D) : scaledNorm p f x ≤ D := by
  rw [scaledNorm,max_le_iff,div_le_iff₀ p.H_pos,mul_comm D]
  simp only [supWall,max_le_iff]
  exact ⟨⟨h1 _,h1 _,h1 _⟩,h2 _,h2 _,h2 _⟩

theorem scaledNorm_nonneg (p : Scale) (f : ℝ → Data) (x : ℝ) : 0 ≤ scaledNorm p f x :=
  le_trans ((abs_nonneg _).trans (le_max_left _ _)) (le_max_right _ _)

theorem scaled_limit (p : Scale) (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x) :
    Tendsto (fun y => distance p (f y) (f x) / |y-x|) (𝓝[≠] x) (𝓝 (scaledNorm p f x)) := by
  have hp (i : Wall) := ((position_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt.tendsto_slope.abs
  have hv (i : Wall) := ((velocity_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt.tendsto_slope.abs
  have hh := (((hp .frame1).max ((hp .frame3).max (hp .curvature))).div_const p.H).max
    ((hv .frame1).max ((hv .frame3).max (hv .curvature)))
  refine hh.congr' (.of_forall fun y => ?_)
  simp only [slope_def_field,abs_div,max_div_div_right (abs_nonneg (y-x)),position,velocity,
    distance,maxGap,coord,walls,Pi.zero_apply]
  rw [div_right_comm _ _ p.H,max_div_div_right (abs_nonneg _)]

theorem scaled_derivative (p : Scale) {g : ℝ → ℝ} {C : ℝ}
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hg : ContDiffAt ℝ 1 g x)
    (hh : ∀ᶠ y in 𝓝 x, |g y-g x| ≤ C * distance p (f y) (f x)) :
    |deriv g x| ≤ C * scaledNorm p f x := by
  refine le_of_tendsto_of_tendsto
    ((hg.differentiableAt one_ne_zero).hasDerivAt.tendsto_slope.abs)
    ((scaled_limit p hf).const_mul C) ?_
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_field,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hy (abs_nonneg _)

namespace Stops
variable (h : Stops f x τ p a c s) (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hs : s ≤ p.H)
include h hf hs

theorem time_deriv :
    |deriv τ x| ≤ 20*p.B*p.H*scaledNorm p f x := by
  have ht := h.travel hf
  obtain ⟨z,_⟩ := h.self_of_nhds
  refine scaled_derivative p hf (ht.time_smooth hf) ?_
  obtain ⟨w,hw⟩ := ht.self_of_nhds
  filter_upwards [ht] with y hy
  obtain ⟨v,hv⟩ := hy
  rw [hw,hv]
  exact v.scaled_time w (z.horizon hs) (distance_le.mp le_rfl)

theorem errors :
    ∀ᶠ y in 𝓝 x, ErrClose (f y) (f x) (τ y) (τ x)
      (21*p.err*p.B*p.H*distance p (f y) (f x)) := by
  have ht := h.travel hf
  obtain ⟨z,_⟩ := h.self_of_nhds
  obtain ⟨w,hw⟩ := ht.self_of_nhds
  filter_upwards [ht] with y hy
  obtain ⟨v,hv⟩ := hy
  rw [hw,hv]
  exact v.scaled_error w (z.horizon hs) (distance_le.mp le_rfl)

theorem dir_deriv (i : Wall) :
    |deriv (fun y => dirErr (f y) (τ y) i) x| ≤
      21*p.err*p.B*p.H*scaledNorm p f x := by
  refine scaled_derivative p hf ((h.travel hf).direction_smooth hf i) ?_
  exact (h.errors hf hs).mono fun _ hv => hv.dir i

theorem pos_deriv (i : Wall) :
    |deriv (fun y => posErr (f y) (τ y) i) x| ≤
      21*p.err*p.B*p.H*scaledNorm p f x := by
  refine scaled_derivative p hf ?_ ((h.errors hf hs).mono fun _ hv => hv.pos i)
  have ht := (h.travel hf).time_smooth hf
  simp only [posErr,predict]
  exact (position_smooth hf ht i).sub
    ((position_smooth hf (τ := fun _ => 0) contDiffAt_const i).add
      (ht.mul (velocity_smooth hf (τ := fun _ => 0) contDiffAt_const i)))

end Stops
end Bianchi32.Free
