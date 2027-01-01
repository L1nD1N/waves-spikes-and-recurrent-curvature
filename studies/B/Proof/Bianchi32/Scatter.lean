module
public import Bianchi32.ScatterDifferential

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open scoped Topology

/-! Quantitative one-wall scattering for actual solutions.

Use scale_of_separation and window to check the hypotheses in the
original coordinates. The output time M is fixed on the whole incoming
family. The comparison uses the Lorentz reflection of the physical
velocity normalized by its new height, even at finite cut height.

Window.map_estimates gives the value bounds and Window.pair_estimates
the two-input Lipschitz bounds. Family.first_variation gives the
corresponding first variations. With B fixed, the displacement bound
has one factor 1+M. The velocity error is bounded by
10^31 B^6 (1+M)^2 exp(-2L), including its Lipschitz constant. -/

variable {i : Wall} {d e : Data} {L H M B D V x : ℝ} {F : ℝ → Data}

def positionError (i : Wall) (d : Data) (M : ℝ) (j : Wall) :=
  coord j (walls (pt d M)) - coord j (reflect i (walls (pt d 0)))

def shift (i j : Wall) (L : ℝ) :=
  coord j (reflect i ⟨L,L,L⟩) - L

theorem shift_eq (i j : Wall) (Y : W) :
    coord j (reflect i Y) = coord j Y + shift i j (coord i Y) := by
  cases i <;> cases j <;> simp only [coord,reflect,shift] <;> ring

theorem shift_le (i j : Wall) (hl : 0 ≤ L) : |shift i j L| ≤ 2*L := by
  cases i <;> cases j <;> simp only [coord,reflect,shift,abs_le] <;> constructor <;> linarith

theorem rapid_formula (L M B : ℝ) :
    Scatter.rapid L M B = 10^31*B^6*(1+M)^2*Real.exp (-2*L) := by
  unfold Scatter.rapid tailFactor poly tiny
  ring

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w

theorem offset_eq (j : Wall) :
    positionError i d M j = displacement d M j - shift i j L := by
  rw [positionError,shift_eq,w.active,displacement]
  ring

theorem map_estimates :
    L ≤ coord i (walls (pt d M)) ∧ 1 ≤ B * coord i (vel (pt d M)) ∧
    (∀ j, j ≠ i → H ≤ coord j (walls (pt d M))) ∧
    ∀ j, |displacement d M j| ≤ 12*M ∧ |positionError i d M j| ≤ 12*M+2*L ∧
      |dirError i d M j| ≤ Scatter.rapid L M B := by
  obtain ⟨hc,ho,hf,hd⟩ := observation w
  refine ⟨hc,ho,hf,fun j => ⟨hd j,?_,(w.directional w (gap_pair d d) j).left⟩⟩
  rw [w.offset_eq]
  exact (abs_sub _ _).trans (add_le_add (hd j) (shift_le _ _ w.level))

include v h

theorem pair_estimates (j : Wall) :
    |displacement d M j-displacement e M j| ≤ positionLip M B * budget L D V ∧
    |positionError i d M j-positionError i e M j| ≤ positionLip M B * budget L D V ∧
    |dirError i d M j-dirError i e M j| ≤ Scatter.rapid L M B * D := by
  rw [w.offset_eq,v.offset_eq,sub_sub_sub_cancel_right]
  exact ⟨w.displacement_lip v h j,w.displacement_lip v h j,(w.directional v h j).lip⟩

end Window

namespace Family
variable (w : Family F x i L H M B) (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x)
include w hf

theorem position_deriv (j : Wall) :
    |deriv (fun y => positionError i (F y) M j) x| ≤
      positionLip M B * budget L (initialNorm F x) (dirNorm F x) := by
  have he : (fun y => positionError i (F y) M j) =ᶠ[𝓝 x]
      (fun y => displacement (F y) M j - shift i j L) := by
    filter_upwards [w] with y hy using hy.offset_eq j
  rw [he.deriv_eq,deriv_sub_const]
  exact w.displacement_deriv hf j

theorem first_variation {U V : W}
    (hu : ∀ j, HasDerivAt (position F 0 j) (coord j U) x)
    (hv : ∀ j, HasDerivAt (velocity F 0 j) (coord j V) x)
    (j : Wall) :
    |deriv (position F (fun _ => M) j) x - coord j (reflect i U)| ≤
      positionLip M B * budget L (initialNorm F x) (dirNorm F x) ∧
    |deriv (velocity F (fun _ => M) j) x -
      coord j (Co.diffRef i (vel (pt (F x) 0)) V)| ≤
        Scatter.rapid L M B * initialNorm F x := by
  have hp := (position_smooth hf (τ := fun _ => M) contDiffAt_const j).differentiableAt one_ne_zero
  have hq := (velocity_smooth hf (τ := fun _ => M) contDiffAt_const j).differentiableAt one_ne_zero
  have hh := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
    (reflection_height (sector (F x) 0) i)).ne'
  have hu' := hp.hasDerivAt.sub (reflected_deriv (P := fun y => walls (pt (F y) 0)) hu i j)
  have hv' := hq.hasDerivAt.sub
    (normalized_deriv (P := fun y => vel (pt (F y) 0)) hv hh j)
  rw [←hu'.deriv,←hv'.deriv]
  exact ⟨w.position_deriv hf j,w.direction_deriv hf j⟩

end Family
end Bianchi32.Scatter
