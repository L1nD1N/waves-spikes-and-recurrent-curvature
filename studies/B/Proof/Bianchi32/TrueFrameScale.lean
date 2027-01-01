module
public import Bianchi32.TrueFrameField
public import Bianchi32.FreeLimit

@[expose] public section
noncomputable section
namespace Bianchi32.Flight.Passage
open BianchiZero BianchiAttractor Set Filter Free Chamber TrueFrame
open scoped Topology

/-! Common time scales for a single wall. During any interval of length
proportional to L the two nonincident walls stay beyond L. -/

def duration (a L : ℝ) : ℝ := 3 * (L/a)

variable {i : Wall} {d : ℕ → Data} {T L : ℕ → ℝ} {Y P : W} {a : ℝ}

theorem duration_small (H : Scales T L) (a : ℝ) :
    Tendsto (fun n => duration a (L n)/T n) atTop (𝓝 0) := by
  have hh := (H.small.div_const a).const_mul 3
  rw [zero_div,mul_zero] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  unfold duration
  ring

theorem limit_tiny (H : Scales T L) :
    Tendsto (fun n => tiny (L n)) atTop (𝓝 0) := by
  have hh := (H.rapid 0).mul (H.rapid 0)
  rw [zero_mul] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  simp only [tiny,pow_zero,one_mul,←Real.exp_add]
  congr 1
  ring

theorem limit_err (H : Scales T L) :
    Tendsto (fun n => err (L n)) atTop (𝓝 0) := by
  simpa only [err,mul_zero] using (limit_tiny H).const_mul 64

theorem limit_budget (H : Scales T L) (a : ℝ) :
    Tendsto (fun n => err (L n)*duration a (L n)) atTop (𝓝 0) := by
  have hh := (((H.rapid 1).mul (H.rapid 0)).mul (duration_small H a)).const_mul 64
  rw [zero_mul,zero_mul,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [pow_one,pow_zero,one_mul,err,tiny,show -2 * L n = -L n + -L n by ring,
    Real.exp_add]
  field_simp

theorem passive_interval (H : Scales T L) (h : AtRay d T Y P)
    (hy : ∀ j : Wall, j ≠ i → 0 < coord j Y) (a : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 (duration a (L n)), Far i (L n) (orbit (d n).val t) := by
  have hh : ∀ᶠ n in atTop, ∀ j : Wall, j ≠ i →
      L n ≤ coord j (walls (orbit (d n).val 0)) - 12 * duration a (L n) := by
    apply eventually_walls
    intro j
    by_cases hj : j = i
    · exact .of_forall fun _ hne => (hne hj).elim
    have hu := (h.logs j).sub ((duration_small H a).const_mul 12)
    rw [mul_zero,sub_zero] at hu
    have hv := limit_above H
      (y := fun n => coord j (walls (orbit (d n).val 0)) - 12 * duration a (L n))
      (by simpa only [sub_div,mul_div_assoc] using hu) (hy j hj)
    exact hv.mono fun _ hn _ => hn
  filter_upwards [hh] with n hn t ht j hj
  have hw := (abs_le.mp (wall_change (d n) j t)).1
  rw [abs_of_nonneg ht.1] at hw
  linarith only [hw,ht.2,hn j hj]

theorem limit_logs (H : Scales T L) (h : AtRay d T Y P) (a : ℝ) (i : Wall) :
    Tendsto (fun n => coord i (walls (orbit (d n).val (duration a (L n)))) / T n)
      atTop (𝓝 (coord i Y)) := by
  have he := (duration_small H a).abs.const_mul 12
  rw [abs_zero,mul_zero] at he
  refine limit_diff (h.logs i) he ?_
  filter_upwards [H.top.eventually (eventually_gt_atTop 0)] with n hn
  rw [←sub_div,abs_div,abs_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (wall_change _ _ _) (abs_nonneg _)

/-- Assemble the scaled position and direction estimates using the
same elapsed time for every data point at a given cut height. -/
theorem assemble (H : Scales T L) (h : AtRay d T Y P) {Q : W} (a : ℝ)
    (hc : ∀ᶠ n in atTop, Above (L n) (walls (orbit (d n).val (duration a (L n)))))
    (hx : Tendsto (fun n => orbit (d n).val (duration a (L n)) 0) atTop (𝓝 (X Q)))
    (hz : Tendsto (fun n => orbit (d n).val (duration a (L n)) 1) atTop (𝓝 (Z Q))) :
    ∃ t : ℕ → ℝ, Tendsto (fun n => t n / T n) atTop (𝓝 0) ∧
      Clear (fun n => advance (d n) (t n)) L ∧
      AtRay (fun n => advance (d n) (t n)) T Y Q := by
  refine ⟨fun n => duration a (L n),duration_small H a,?_,?_,?_,?_⟩
  · simpa only [Clear,Above,run_advance,add_zero] using hc
  · simpa only [run_advance,add_zero] using limit_logs H h a
  · simpa only [run_advance,add_zero] using hx
  · simpa only [run_advance,add_zero] using hz

end Bianchi32.Flight.Passage
