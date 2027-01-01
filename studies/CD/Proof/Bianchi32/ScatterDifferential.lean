module
public import Bianchi32.ScatterIncrements
public import Bianchi32.FreeDifferential
public import Bianchi32.Coframe

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open BianchiPast (Sector)
open scoped Topology

/-! First variations along a C¹ family through the incoming section.
The outgoing velocity is compared directly to the differential of the
normalized Lorentz reflection. No derivative of a hitting time enters,
because the same observation time is used throughout the family. -/

variable {q : State} {i j : Wall} {d e : Data} {L H M B D V x : ℝ} {F : ℝ → Data}

def Family (F : ℝ → Data) (x : ℝ) (i : Wall) (L H M B : ℝ) :=
  ∀ᶠ y in 𝓝 x, Scatter.Window (F y) i L H M B

def dirNorm (F : ℝ → Data) (x : ℝ) :=
  supWall fun i => |deriv (velocity F 0 i) x|

theorem gap_pair (d e : Data) :
    Pair d e (gap (pt d 0) (pt e 0)) (maxGap (vel (pt d 0)) (vel (pt e 0))) :=
  ⟨gap_le.mp le_rfl,maxGap_le.mp le_rfl,le_max_right _ _⟩

theorem dir_limit (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x) :
    Tendsto (fun y => maxGap (vel (pt (F y) 0)) (vel (pt (F x) 0)) / |y-x|)
      (𝓝[≠] x) (𝓝 (dirNorm F x)) := by
  have hv (i : Wall) := ((velocity_smooth hf (τ := 0) contDiffAt_const i).differentiableAt
    one_ne_zero).hasDerivAt.tendsto_slope.abs
  refine ((hv .frame1).max ((hv .frame3).max (hv .curvature))).congr' (.of_forall fun y => ?_)
  simp only [slope_def_field,abs_div,max_div_div_right (abs_nonneg (y-x)),velocity,
    maxGap,coord,pt,Pi.zero_apply]

theorem reflection_height (h : Sector q) (i : Wall) :
    1/3 ≤ height (reflect i (vel q)) := by
  have hx := (abs_le.mp (BianchiPast.coord _ h.1 0)).1
  cases i <;> simp only [height,reflect,vel,ray] <;> linarith

theorem reflection_smooth (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x) (i j : Wall) :
    ContDiffAt ℝ 1 (fun y => coord j (ideal i (pt (F y) 0))) x := by
  have hp := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
    (reflection_height (sector (F x) 0) i)).ne'
  let P := fun y => reflect i (vel (pt (F y) 0))
  have hs (j : Wall) : ContDiffAt ℝ 1 (fun y => coord j (P y)) x := by
    have hu := velocity_smooth hf (τ := fun _ => 0) contDiffAt_const
    have hm : ContDiffAt ℝ 1 (fun y => (vel (pt (F y) 0)).m) x := hu .frame1
    have hb : ContDiffAt ℝ 1 (fun y => (vel (pt (F y) 0)).u) x := hu .frame3
    have hv : ContDiffAt ℝ 1 (fun y => (vel (pt (F y) 0)).v) x := hu .curvature
    cases i <;> cases j <;> simp only [P,reflect,coord] <;> fun_prop
  have he : ContDiffAt ℝ 1 (fun y => height (P y)) x :=
    (((hs .frame1).add (contDiffAt_const.mul (hs .frame3))).div_const 3).add
      ((hs .curvature).div_const 2)
  have hh := (he.inv hp).mul (hs j)
  cases j <;> exact hh

theorem reflected_deriv {P : ℝ → W} {U : W}
    (h : ∀ j, HasDerivAt (fun y => coord j (P y)) (coord j U) x) (i j : Wall) :
    HasDerivAt (fun y => coord j (reflect i (P y))) (coord j (reflect i U)) x := by
  cases i <;> cases j
  · exact (h .frame1).neg
  · exact (h .frame3).add (h .frame1)
  · exact h .curvature
  · exact (h .frame1).add (h .frame3)
  · exact (h .frame3).neg
  · exact (h .curvature).add ((h .frame3).const_mul 2)
  · exact h .frame1
  · exact (h .frame3).add ((h .curvature).const_mul 2)
  · exact (h .curvature).neg

theorem normalized_deriv {P : ℝ → W} {U : W}
    (h : ∀ j, HasDerivAt (fun y => coord j (P y)) (coord j U) x)
    (he : height (reflect i (P x)) ≠ 0) (j : Wall) :
    HasDerivAt (fun y => coord j (unitDir (reflect i (P y))))
      (coord j (Co.diffRef i (P x) U)) x := by
  have hr := reflected_deriv h i
  have hd : HasDerivAt (fun y => height (reflect i (P y))) (height (reflect i U)) x :=
    (((hr .frame1).add ((hr .frame3).const_mul 2)).div_const 3).add
      ((hr .curvature).div_const 2)
  have hh := (hd.inv he).mul (hr j)
  cases j <;> convert! hh using 1 <;>
    simp only [Co.diffRef,Co.minus,Co.refP,unitDir,mulW,coord,Pi.inv_apply] <;>
    field_simp <;> ring

namespace Family
variable (w : Family F x i L H M B) (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x)
include hf

theorem state_smooth (M : ℝ) :
    ContDiffAt ℝ 1 (fun y => pt (F y) M) x :=
  contDiff_orbit_joint.contDiffAt.comp (f := fun y => ((F y).val,M)) x (hf.prodMk contDiffAt_const)

theorem flow_smooth (M : ℝ) :
    ContDiffAt ℝ 1 (fun y => (Flight.advance (F y) M).val) x :=
  contDiff_flow_joint.contDiffAt.comp (f := fun y => ((F y).val,M)) x (hf.prodMk contDiffAt_const)

theorem direction_smooth (i j : Wall) (M : ℝ) :
    ContDiffAt ℝ 1 (fun y => dirError i (F y) M j) x :=
  (velocity_smooth hf (τ := fun _ => M) contDiffAt_const j).sub (reflection_smooth hf i j)

theorem displacement_smooth (j : Wall) (M : ℝ) :
    ContDiffAt ℝ 1 (fun y => displacement (F y) M j) x :=
  (position_smooth hf (τ := fun _ => M) contDiffAt_const j).sub
    (position_smooth hf (τ := 0) contDiffAt_const j)

include w

theorem direction_deriv (j : Wall) :
    |deriv (fun y => dirError i (F y) M j) x| ≤ Scatter.rapid L M B * initialNorm F x := by
  refine derivative_bound hf (direction_smooth hf i j M) ?_
  filter_upwards [w] with y hy
  exact (hy.directional w.self_of_nhds (gap_pair _ _) j).lip

theorem displacement_deriv (j : Wall) :
    |deriv (fun y => displacement (F y) M j) x| ≤
      positionLip M B * budget L (initialNorm F x) (dirNorm F x) := by
  have hh := ((dir_limit hf).add ((norm_limit hf).const_mul (tiny L))).const_mul (positionLip M B)
  refine le_of_tendsto_of_tendsto
    (((displacement_smooth hf j M).differentiableAt one_ne_zero).hasDerivAt.tendsto_slope.abs)
    hh ?_
  filter_upwards [w.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_field,abs_div,←mul_div_assoc,←add_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (hy.displacement_lip w.self_of_nhds (gap_pair _ _) j) (abs_nonneg _)

end Family
end Bianchi32.Scatter
