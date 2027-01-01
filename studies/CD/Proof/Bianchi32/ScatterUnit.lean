module
public import Bianchi32.ScatterUnitInputs
public import Bianchi32.CoIdeal

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open BianchiPast (Sector)
open scoped Topology

/-! Exact unit directions and their angular first variations at the
common observation time, compared with the Lorentz wall action. -/

variable {i : Wall} {d : Data} {L H M B D V x : ℝ} {F : ℝ → Data}

theorem unit_deriv (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x)
    (hL : 10 ≤ L) (hu : Above L (walls (pt (F x) 0))) (j : Wall) :
    HasDerivAt (unitVelocity F j)
      (coord j (mulW (Free.alpha F x) (Co.rot (unitVel (pt (F x) 0))))) x := by
  have hh := ((unitVelocity_smooth hL hf hu j).differentiableAt one_ne_zero).hasDerivAt
  rw [unitVelocity_deriv hL hf hu j] at hh
  cases j <;> exact hh

namespace Family
variable (w : Family F x i L H M B) (hf : ContDiffAt ℝ 1 (fun y => (F y).val) x) (hL : 10 ≤ L)
include w hf hL

theorem unit_first_variation (j : Wall) :
    let G := fun y => Flight.advance (F y) M
    let P := unitVel (pt (F x) 0)
    |coord j (mulW (Free.alpha G x) (Co.rot (unitVel (pt (G x) 0)))) -
      coord j (mulW (Co.refA i P (Free.alpha F x)) (Co.rot (Co.refP i P)))| ≤
        unitRapid L M B * initialNorm F x := by
  intro G P
  have ha := w.self_of_nhds.above_in
  have hb : Above L (walls (pt (G x) 0)) := by
    simpa only [pt,G,Flight.run_advance,add_zero] using w.self_of_nhds.above_out
  have hu : Co.unit P := unitVel_unit hL (sector (F x) 0) ha
  have hh : height (reflect i P) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (unit_reflection_height hu i)).ne'
  have hd := normalized_deriv (P := fun y => unitVel (pt (F y) 0)) (unit_deriv hf hL ha) hh j
  have he := (unit_deriv (F := G) (flow_smooth hf M) hL hb j).sub hd
  rw [← Co.diffRef_rot i P _ hu hh]
  refine le_of_tendsto_of_tendsto he.tendsto_slope.abs
    ((norm_limit hf).const_mul (unitRapid L M B)) ?_
  filter_upwards [w.filter_mono nhdsWithin_le_nhds] with y hy
  rw [slope_def_field,abs_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  have hc := (hy.unit_directional w.self_of_nhds (gap_pair _ _) hL j).lip
  simpa only [Pi.sub_apply,unitVelocity,G,Flight.run_advance,add_zero,unitError,pt,Co.refP] using hc

end Family
end Bianchi32.Scatter
