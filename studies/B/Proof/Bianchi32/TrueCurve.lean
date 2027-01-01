module
public import Bianchi32.TrueCurveTravel
public import Bianchi32.TrueFrame

@[expose] public section
noncomputable section
namespace Bianchi32.TrueCurve
open BianchiZero BianchiAttractor Set Filter Free Chamber Flight Flight.Passage Flight.TrueFrame
open scoped Topology

/-! The exact curvature passage and the resulting three-wall C⁰
reflection law. The observation time is positive for all sufficiently
large cuts and is negligible in units of the macroscopic scale T. -/

variable {d : ℕ → Data} {T L : ℕ → ℝ} {Y P : W} {a : ℝ}

theorem slope_limit (h : AtRay d T Y P) (hP : Regular P) :
    Tendsto (fun n => |slope (orbit (d n).val 0 0) (orbit (d n).val 0 1) -
      slope (X P) (Z P)|) atTop (𝓝 0) := by
  have hx : X P + 4 ≠ 0 := by linarith [x_lower hP]
  have hh := ((h.z.sub_const 2).div (h.x.add_const 4) hx)
  simpa only [slope,Pi.div_apply,sub_self,abs_zero] using (hh.sub_const (slope (X P) (Z P))).abs

theorem limit_direction {q : ℕ → State} (hP : Regular P) (hbr : X P < a)
    (hs : ∀ n, BianchiPast.Sector (q n))
    (hc : ∀ᶠ n in atTop, a ≤ q n 0)
    (he : Tendsto (fun n => loss P (q n) + q n 4 ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => q n 0) atTop (𝓝 (X (outgoing P))) ∧
    Tendsto (fun n => q n 1) atTop (𝓝 (Z (outgoing P))) := by
  have hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      dist (q n 0) (X (outgoing P)) < ε ∧ dist (q n 1) (Z (outgoing P)) < ε := by
    intro ε hε
    let A := {w : State | dist (w 0) (X (outgoing P)) < ε} ∩
      {w : State | dist (w 1) (Z (outgoing P)) < ε}
    have hA : IsOpen A := (isOpen_lt ((continuous_apply 0).dist continuous_const)
      continuous_const).inter (isOpen_lt ((continuous_apply 1).dist continuous_const) continuous_const)
    obtain ⟨η,hη,hn⟩ := near_exit hP hbr hA (by
      intro w hx hz
      simp only [A,mem_inter_iff,mem_ofPred_eq,hx,hz,dist_self]
      exact ⟨hε,hε⟩)
    filter_upwards [hc,he.eventually_lt_const hη] with n hc he
    exact hn _ (hs n).1 hc he
  exact ⟨Metric.tendsto_nhds.mpr fun ε hε => (hh ε hε).mono fun _ hn => hn.1,
    Metric.tendsto_nhds.mpr fun ε hε => (hh ε hε).mono fun _ hn => hn.2⟩

theorem pass : Pass .curvature := by
  intro d T L Y P H h hP hQ hi _ hy hcut
  obtain ⟨a,C,η,hc⟩ := control hP hi hQ.2.2.1
  let q := fun n => orbit (d n).val (duration a (L n))
  have hs : ∀ n, BianchiPast.Sector (q n) := fun n => sector (d n) _
  have hf := passive_interval H h hy a
  have hb := limit_budget H a
  have he := ((limit_err H).add hb).add (slope_limit h hP)
  rw [zero_add,zero_add] at he
  have hout : ∀ᶠ n in atTop, Above (L n) (walls (q n)) ∧ -1-2*a ≤ q n 0 := by
    filter_upwards [H.cut.eventually (eventually_gt_atTop 0),
      H.cut.eventually (eventually_ge_atTop (4*C)),hcut,hf,
      hb.eventually_lt_const hc.a_pos,he.eventually_lt_const hc.margin]
      with n hL hC hcut hf hb he
    exact traverse hc hL hC hcut hf hb.le he
  have he' : Tendsto (fun n => loss P (q n) + q n 4 ^ 2) atTop (𝓝 0) := by
    have hu := he.add (limit_tiny H)
    rw [zero_add] at hu
    refine squeeze_zero' (.of_forall fun n => add_nonneg
      (add_nonneg (passive_nonneg (q n)) (abs_nonneg _)) (sq_nonneg _)) ?_ hu
    filter_upwards [H.cut.eventually (eventually_gt_atTop 0),hf,hout] with n hL hf ho
    have ht : 0 ≤ duration a (L n) := by
      have := hc.a_pos
      unfold duration
      positivity
    exact add_le_add (loss_bound P ht hf)
      ((n_bound (hs n)).trans (tiny_anti (ho.1 .curvature)))
  obtain ⟨hx,hz⟩ := limit_direction hP hc.branch hs (hout.mono fun _ hn => hn.2) he'
  exact assemble H h a (hout.mono fun _ hn => hn.1) hx hz

end Bianchi32.TrueCurve

namespace Bianchi32.Flight

/-- All three wall passages for actual constrained trajectories, with
the reflected limiting direction and negligible change of scaled position. -/
theorem pass (i : Wall) : Pass i := by
  cases i with
  | frame1 | frame3 => exact TrueFrame.pass (by intro h; cases h)
  | curvature => exact TrueCurve.pass

end Bianchi32.Flight
