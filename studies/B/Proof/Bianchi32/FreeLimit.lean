module
public import Bianchi32.FreeMotion
public import Bianchi32.FlightBase

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight Chamber
open scoped Topology

/-! Free comparison with a moving logarithmic cut. The safety level used
during comparison is half the cut, so both a departure from the cut and a
short continuation beyond the predicted next crossing are permitted. -/

variable {d : ℕ → Data} {T L t : ℕ → ℝ} {Y P : W} {h : ℝ}

theorem eventually_walls {p : ℕ → Wall → Prop}
    (H : ∀ i, ∀ᶠ n in atTop, p n i) : ∀ᶠ n in atTop, ∀ i, p n i := by
  filter_upwards [H .frame1,H .frame3,H .curvature] with n a b c
  intro i
  cases i <;> assumption

theorem limit_diff {f g e : ℕ → ℝ} {x : ℝ}
    (hg : Tendsto g atTop (𝓝 x)) (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, |f n-g n| ≤ e n) : Tendsto f atTop (𝓝 x) := by
  have hh : Tendsto (fun n => f n-g n) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    exact squeeze_zero' (.of_forall fun _ => abs_nonneg _) hf he
  simpa only [zero_add, sub_add_cancel] using hh.add hg

theorem limit_vel (ha : AtRay d T Y P) (hr : Regular P) (i : Wall) :
    Tendsto (fun n => coord i (vel (orbit (d n).val 0))) atTop (𝓝 (coord i P)) := by
  have h := hr.1
  cases i
  · have e : X P + 2 * Z P = P.m := by unfold X Z; ring
    change Tendsto _ _ (𝓝 P.m)
    rw [←e]
    exact ha.x.add (ha.z.const_mul _)
  · have e : -2 * X P - Z P = P.u := by unfold X Z; ring
    change Tendsto _ _ (𝓝 P.u)
    rw [←e]
    exact (ha.x.const_mul _).sub ha.z
  · have e : 2 + 2 * X P = P.v := by unfold X; unfold height at h; linarith
    change Tendsto _ _ (𝓝 P.v)
    rw [←e]
    exact tendsto_const_nhds.add (ha.x.const_mul _)

theorem limit_prediction (ha : AtRay d T Y P) (hr : Regular P)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 h)) (i : Wall) :
    Tendsto (fun n => coord i (prediction (d n) (t n)) / T n) atTop
      (𝓝 (coord i (joint Y P h))) := by
  rw [coord_joint]
  refine ((ha.logs i).add (ht.mul (limit_vel ha hr i))).congr' (.of_forall fun n => ?_)
  simp only [predict,add_div,div_mul_eq_mul_div]

theorem limit_error (H : Scales T L)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 h)) :
    Tendsto (fun n => error (L n / 2) (t n)) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop H.top
  have hh := ((H.rapid 2).mul ((h1.add ht).pow 2)).const_mul 50
  rw [zero_mul,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.top.eventually (eventually_gt_atTop 0)] with n hn
  rw [error,tiny,show -2 * (L n/2) = -L n by ring]
  field_simp

theorem limit_nonneg (H : Scales T L) (hp : 0 < h)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 h)) : ∀ᶠ n in atTop, 0 ≤ t n := by
  filter_upwards [H.top.eventually (eventually_gt_atTop 0),ht.eventually_const_lt hp] with n hn h'
  have hu := (lt_div_iff₀ hn).mp h'
  linarith

theorem eventually_clear (H : Scales T L) (hc : Clear d L)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 h))
    (hb : ∀ᶠ n in atTop, Above (L n/2 + 1) (prediction (d n) (t n))) :
    ∀ᶠ n in atTop, Within (d n) (L n / 2) (t n) := by
  filter_upwards [hc,hb,H.cut.eventually (eventually_ge_atTop 2),
    (limit_error H ht).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hb hL he
  exact clear_segment he (fun i => (show L n / 2 + 1 ≤ L n by linarith).trans (hn i)) hb

theorem limit_above {y : ℕ → ℝ} (H : Scales T L)
    (hy : Tendsto (fun n => y n / T n) atTop (𝓝 h)) (hp : 0 < h) :
    ∀ᶠ n in atTop, L n ≤ y n := by
  filter_upwards [H.top.eventually (eventually_gt_atTop 0),H.small.eventually_lt hy hp] with n hn hh
  exact ((div_lt_div_iff_of_pos_right hn).mp hh).le

theorem limit_within (H : Scales T L) (ha : AtRay d T Y P) (hr : Regular P)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 h)) (ht' : ∀ᶠ n in atTop, 0 ≤ t n)
    (hf : ∀ᶠ n in atTop, Within (d n) (L n / 2) (t n)) :
    AtRay (fun n => advance (d n) (t n)) T (joint Y P h) P := by
  have he := limit_error H ht
  have hv : ∀ i : Wall, Tendsto (fun n => coord i (vel (orbit (d n).val (t n))))
      atTop (𝓝 (coord i P)) := by
    intro i
    refine limit_diff (limit_vel ha hr i) he ?_
    filter_upwards [ht',hf] with n hn hf
    refine (vel_error hn hf i).trans ?_
    have hp := tiny_pos (L n / 2)
    unfold error
    nlinarith only [hp,mul_nonneg hp.le hn,mul_nonneg hp.le (sq_nonneg (t n))]
  constructor
  · intro i
    simp only [run_advance,add_zero]
    refine limit_diff (limit_prediction ha hr ht i) (he.div_atTop H.top) ?_
    filter_upwards [ht',hf,H.top.eventually (eventually_gt_atTop 0)] with n hn hf hT
    rw [←sub_div,abs_div,abs_of_pos hT]
    exact div_le_div_of_nonneg_right (wall_error hn hf i) hT.le
  · simp only [run_advance,add_zero]
    have hx := ((hv .frame1).add ((hv .frame3).const_mul 2)).neg.div_const 3
    refine hx.congr' (.of_forall fun n => ?_)
    simp only [vel,coord,ray]
    ring
  · simp only [run_advance,add_zero]
    have hz := (((hv .frame1).const_mul 2).add (hv .frame3)).div_const 3
    refine hz.congr' (.of_forall fun n => ?_)
    simp only [vel,coord,ray]
    ring

end Bianchi32.Free

namespace Bianchi32.Flight
open BianchiZero BianchiAttractor Set Filter Transport Free Chamber
open scoped Topology

theorem finish : Finish := by
  intro d T L t Y P h H ha hc hr hp hinter ht
  refine limit_within H ha hr ht (limit_nonneg H hp ht) (eventually_clear H hc ht ?_)
  apply eventually_walls
  intro i
  filter_upwards [limit_above H (limit_prediction ha hr ht i) (hinter i),
    H.cut.eventually (eventually_ge_atTop 2)] with n hb hL
  linarith

end Bianchi32.Flight
