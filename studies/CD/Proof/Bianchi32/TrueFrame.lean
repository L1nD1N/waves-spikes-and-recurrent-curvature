module
public import Bianchi32.TrueFrameTravel

@[expose] public section
noncomputable section
namespace Bianchi32.Flight.TrueFrame
open BianchiZero BianchiAttractor Set Filter Free Chamber Passage
open scoped Topology

/-! Reflection law at the two frame walls for the full, constrained
equations. The observation time is a fixed multiple of the moving cut L. -/

variable {i : Wall} {d : ℕ → Data} {T L : ℕ → ℝ} {a : ℝ} {Y P : W}

theorem component_limit (h : AtRay d T Y P) (i : Wall) :
    Tendsto (fun n => orbit (d n).val 0 (tangent i)) atTop (𝓝 (component i P)) := by
  cases i
  · exact h.x
  · exact h.z
  · exact h.x

theorem reflected (hi : i ≠ .curvature) (hP : Regular P) :
    unitDir (reflect i P) = reflect i P := by
  have hh : height (reflect i P) = 1 := by
    have := hP.1
    cases i with
    | curvature => exact (hi rfl).elim
    | frame1 | frame3 => simp only [height,reflect] at this ⊢; linarith
  simp [unitDir,hh,Transport.mulW]

theorem limit_components (hi : i ≠ .curvature) (hP : Regular P) {q : ℕ → State}
    (ht : Tendsto (fun n => q n (tangent i)) atTop (𝓝 (component i P)))
    (hn : Tendsto (fun n => coord i (vel (q n))) atTop (𝓝 (-coord i P))) :
    Tendsto (fun n => q n 0) atTop (𝓝 (X (unitDir (reflect i P)))) ∧
    Tendsto (fun n => q n 1) atTop (𝓝 (Z (unitDir (reflect i P)))) := by
  rw [reflected hi hP]
  cases i with
  | curvature => exact (hi rfl).elim
  | frame1 =>
    have e1 : X (reflect .frame1 P) = X P := by unfold X reflect; ring
    have e2 : Z (reflect .frame1 P) = (-P.m - X P)/2 := by unfold Z X reflect; ring
    rw [e1,e2]
    refine ⟨ht,((hn.sub ht).div_const 2).congr' (.of_forall fun n => ?_)⟩
    simp only [vel,coord,ray,tangent]
    ring
  | frame3 =>
    have e1 : Z (reflect .frame3 P) = Z P := by unfold Z reflect; ring
    have e2 : X (reflect .frame3 P) = -(-P.u + Z P)/2 := by unfold Z X reflect; ring
    rw [e1,e2]
    refine ⟨((hn.add ht).neg.div_const 2).congr' (.of_forall fun n => ?_),ht⟩
    simp only [vel,coord,ray,tangent]
    ring

theorem normal_limit (hi : i ≠ .curvature) (H : Scales T L) (hP : Regular P)
    (hinc : coord i P < 0) {q : ℕ → State}
    (hs : ∀ n, BianchiPast.Sector (q n))
    (hc : ∀ᶠ n in atTop, Above (L n) (walls (q n)) ∧ 0 ≤ coord i (vel (q n)))
    (ht : Tendsto (fun n => q n (tangent i)) atTop (𝓝 (component i P))) :
    Tendsto (fun n => coord i (vel (q n))) atTop (𝓝 (-coord i P)) := by
  have hh : Tendsto (fun n => coord i (vel (q n))^2 + 3*q n (tangent i)^2) atTop (𝓝 12) :=
    limit_diff tendsto_const_nhds (limit_err H)
      (hc.mono fun n hn => exit_estimate hi (hs n) hn.1)
  have he := hh.sub ((ht.pow 2).const_mul 3)
  rw [show 12 - 3 * component i P ^ 2 = (-coord i P)^2 by linarith [energy hi hP]] at he
  have hh' := he.sqrt
  rw [Real.sqrt_sq (neg_pos.mpr hinc).le] at hh'
  refine hh'.congr' ?_
  filter_upwards [hc] with n hn
  rw [add_sub_cancel_right,Real.sqrt_sq hn.2]

theorem pass (hi : i ≠ .curvature) : Pass i := by
  intro d T L Y P H h hP _ hinc _ hy hcut
  let a := -coord i P / 8
  have ha : 0 < a := div_pos (neg_pos.mpr hinc) (by norm_num)
  have heq : coord i P = -8*a := by unfold a; ring
  have hp : 0 < min a (a^2) := lt_min ha (by positivity)
  have hf := passive_interval H h hy a
  have ht := component_limit h i
  let q := fun n => orbit (d n).val (duration a (L n))
  have hs : ∀ n, BianchiPast.Sector (q n) := fun n => sector (d n) _
  have hc : ∀ᶠ n in atTop, Above (L n) (walls (q n)) ∧ 0 ≤ coord i (vel (q n)) := by
    filter_upwards [H.cut.eventually (eventually_gt_atTop (12/a)),hcut,hf,
      (limit_err H).eventually_lt_const hp,(limit_budget H a).eventually_lt_const hp,
      Metric.tendsto_nhds.mp ht (a^2) (by positivity)] with n hL hcut hf he hb ht
    have hL' := (div_lt_iff₀ ha).mp hL
    have hL0 := (show 0 < 12/a by positivity).trans hL
    have htime : 12 < a^2 * (L n/a) := by
      rw [show a^2 * (L n/a) = L n*a by field_simp]
      exact hL'
    rw [Real.dist_eq] at ht
    obtain ⟨hc,hn⟩ := traverse hi hP ha heq hL0 htime hcut hf he.le hb.le ht.le
    exact ⟨hc, (by linarith : 0 ≤ 2*a).trans hn⟩
  have htan : Tendsto (fun n => q n (tangent i)) atTop (𝓝 (component i P)) := by
    refine limit_diff ht (limit_budget H a) ?_
    filter_upwards [H.cut.eventually (eventually_gt_atTop 0),hf] with n hL hf
    exact tangent_change hi (by unfold duration; positivity) hf
  have hn := normal_limit hi H hP hinc hs hc htan
  obtain ⟨hx,hz⟩ := limit_components (q := q) hi hP htan hn
  exact assemble H h a (hc.mono fun _ h => h.1) hx hz

end Bianchi32.Flight.TrueFrame
