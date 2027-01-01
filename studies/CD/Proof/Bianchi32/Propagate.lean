module
public import Bianchi32.FlightBounds
public import Bianchi32.Selection
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber Set Transport
open scoped Topology

theorem advance_add (d : Data) (s t : ℝ) :
    advance (advance d s) t = advance d (s+t) := by
  apply Subtype.ext
  change ratios (orbit (advance d s).val t) = _
  rw [run_advance]
  rfl

theorem advance_cont : Continuous (fun z : Data × ℝ => advance z.1 z.2) := by
  have hc : Continuous (fun z : Data × ℝ => orbit z.1.val z.2) :=
    by
      have H : Continuous (fun z : Data × ℝ => (z.1.val,z.2)) := by fun_prop
      simpa only [Function.comp_def] using jointly_continuous.comp H
  have h := ratios_smooth.continuousOn.comp_continuous hc (fun z => a_strict z.1 z.2)
  exact h.subtype_mk (fun z => (advance z.1 z.2).property)

theorem advance_late {d : Data} {O : Set Data} {N : ℕ} (h : LateState O N d)
    {t : ℝ} (ht : 0 ≤ t) : LateState O N (advance d t) := by
  obtain ⟨x,hx,s,hs,he⟩ := h
  refine ⟨x,hx,s+t,by linarith,?_⟩
  change ratios (orbit d.val t) = _
  rw [he,ratio_shift]

theorem scale_available {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    ∃ L, Scales T L := by
  refine ⟨fun n => Real.sqrt (T n), hT, Real.tendsto_sqrt_atTop.comp hT, ?_, ?_⟩
  · have hs := Real.tendsto_sqrt_atTop.comp hT
    refine hs.inv_tendsto_atTop.congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, Pi.inv_apply]
    have hp := Real.sqrt_pos.mpr hn
    field_simp
    exact (Real.sq_sqrt hn.le).symm
  · intro j
    have hs := Real.tendsto_sqrt_atTop.comp hT
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2*j)).comp hs).congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply,pow_mul,Real.sq_sqrt hn.le]

theorem height_add (Y P : W) {t : ℝ} (h : height P = 1) :
    height (joint Y P t) = height Y + t := by
  simp only [joint,height] at *
  linear_combination t*h

theorem reg_first {Y P Z D : W} (g : GoodPath Y P Z D) : Regular P := by
  cases g <;> assumption

theorem gain {Y P Z D : W} (g : GoodPath Y P Z D) : height Y < height Z := by
  induction g with
  | free reg pos =>
    rw [height_add _ _ reg.1]
    linarith
  | hit reg pos inc con sep rest ih =>
    rw [height_add _ _ reg.1] at ih
    linarith

theorem clear_of_inside {d : ℕ → Data} {T L : ℕ → ℝ} {Y P : W}
    (sc : Scales T L) (atR : AtRay d T Y P) (h : Inside Y) : Clear d L := by
  have far (i : Wall) : ∀ᶠ n in atTop, L n ≤ coord i (walls (orbit (d n).val 0)) := by
    filter_upwards [sc.top.eventually (eventually_gt_atTop 0),
      sc.small.eventually_lt (atR.logs i) (h i)] with n hn hn'
    exact ((div_lt_div_iff_of_pos_right hn).mp hn').le
  filter_upwards [far .frame1,far .frame3,far .curvature] with n a b c i
  cases i <;> assumption

theorem propagate (go : Enter) (done : Finish) (turn : ∀ i, Pass i)
    {T L : ℕ → ℝ} (sc : Scales T L)
    {Y P Z D : W} (g : GoodPath Y P Z D) (hz : Inside Z)
    {d : ℕ → Data} {t : ℕ → ℝ}
    (atR : AtRay d T Y P) (clear : Clear d L)
    (ht : Tendsto (fun n => t n / T n) atTop (𝓝 (height Z - height Y))) :
    AtRay (fun n => advance (d n) (t n)) T Z D := by
  induction g generalizing d t with
  | free reg pos =>
    rw [height_add _ _ reg.1,add_sub_cancel_left] at ht
    exact done sc atR clear reg pos hz ht
  | @hit Y P Z D i h reg pos inc con sep rest ih =>
    obtain ⟨a,ha,ha',hc⟩ := go sc atR clear reg pos inc con sep
    obtain ⟨b,hb,hb',hc'⟩ := turn i sc ha' reg (reg_first rest) inc con sep (by simpa using hc)
    have hlim : Tendsto (fun n => (t n - a n - b n) / T n) atTop
        (𝓝 (height Z - height (joint Y P h))) := by
      rw [height_add _ _ reg.1,←sub_sub]
      simpa only [sub_zero,sub_div] using ((ht.sub ha).sub hb)
    have hi := ih hz hc' hb' hlim
    have he : (fun n => advance (advance (advance (d n) (a n)) (b n)) (t n - a n - b n)) =
        (fun n => advance (d n) (t n)) := by
      funext n
      rw [advance_add,advance_add]
      congr 1
      ring
    rw [he] at hi
    exact hi

end Bianchi32.Flight
