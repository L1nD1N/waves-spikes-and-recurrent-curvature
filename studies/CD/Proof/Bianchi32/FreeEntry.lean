module
public import Bianchi32.FreeLimit

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight Chamber
open scoped Topology

/-! Enter the next logarithmic section. The reference line is followed to
one unit *past* the incoming section. Its endpoint remains above the safety
level, and the intermediate value theorem then provides an exact crossing. -/

variable {d : ℕ → Data} {T L t : ℕ → ℝ} {Y P : W} {h : ℝ} {i : Wall}

def arrival (d : Data) (i : Wall) (c : ℝ) : ℝ :=
  (c - coord i (walls (orbit d.val 0))) / coord i (vel (orbit d.val 0))

theorem arrival_eq (d : Data) (c : ℝ) (hi : coord i (vel (orbit d.val 0)) ≠ 0) :
    coord i (prediction d (arrival d i c)) = c := by
  rw [predict,arrival,div_mul_cancel₀ _ hi]
  ring

theorem limit_arrival {c : ℕ → ℝ} (ha : AtRay d T Y P) (hr : Regular P)
    (hi : coord i P < 0) (hh : coord i (joint Y P h) = 0)
    (hc : Tendsto (fun n => c n / T n) atTop (𝓝 0)) :
    Tendsto (fun n => arrival (d n) i (c n) / T n) atTop (𝓝 h) := by
  have H := (hc.sub (ha.logs i)).div (limit_vel ha hr i) hi.ne
  rw [coord_joint] at hh
  rw [show (0-coord i Y)/coord i P = h from (div_eq_iff hi.ne).mpr (by linarith)] at H
  refine H.congr' (.of_forall fun n => ?_)
  simp only [arrival,Pi.div_apply,sub_div,div_right_comm]

theorem limit_hit {a : ℕ → ℝ} (H : Scales T L) (ha : AtRay d T Y P) (hr : Regular P)
    (hi : coord i P < 0) (hh : coord i (joint Y P h) = 0)
    (ha' : Tendsto (fun n => a n / T n) atTop (𝓝 h))
    (hf : ∀ᶠ n in atTop, Within (d n) (L n / 2) (a n))
    (hs : ∀ᶠ n in atTop, t n ∈ Icc 0 (a n))
    (hit : ∀ᶠ n in atTop, coord i (walls (orbit (d n).val (t n))) = L n) :
    Tendsto (fun n => t n / T n) atTop (𝓝 h) := by
  let c (n : ℕ) := coord i (prediction (d n) (t n))
  have hc : Tendsto (fun n => c n / T n) atTop (𝓝 0) := by
    refine limit_diff H.small ((limit_error H ha').div_atTop H.top) ?_
    filter_upwards [hf,hs,hit,H.top.eventually (eventually_gt_atTop 0)] with n hn hs' he hT
    rw [←sub_div,abs_div,abs_of_pos hT,abs_sub_comm]
    nth_rw 1 [←he]
    exact div_le_div_of_nonneg_right ((wall_error hs'.1 (hn.mono hs'.2) i).trans
      (error_mono _ hs'.1 hs'.2)) hT.le
  refine (limit_arrival ha hr hi hh hc).congr' ?_
  filter_upwards [(limit_vel ha hr i).eventually (gt_mem_nhds hi)] with n hn
  change coord i (vel (orbit (d n).val 0)) < 0 at hn
  simp only [arrival,c,predict,add_sub_cancel_left,mul_div_cancel_right₀ _ hn.ne]

theorem crossing {d : Data} {L a : ℝ} (ha : 0 ≤ a)
    (hc : L ≤ coord i (walls (orbit d.val 0)))
    (hf : Within d (L / 2) a) (he : error (L / 2) a < 1)
    (hp : coord i (prediction d a) = L-1) :
    ∃ s ∈ Icc 0 a, coord i (walls (orbit d.val s)) = L := by
  have hu := (abs_lt.mp ((wall_error ha hf i).trans_lt he)).2
  exact intermediate_value_Icc' ha (wall_cont i d).continuousOn
    (show L ∈ Icc (coord i (walls (orbit d.val a))) (coord i (walls (orbit d.val 0)))
      from ⟨by linarith,hc⟩)

theorem eventual_select {p : ℕ → ℝ → Prop} (hp : ∀ᶠ n in atTop, ∃ t, p n t) :
    ∃ t : ℕ → ℝ, ∀ᶠ n in atTop, p n (t n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  have h : ∀ n : ℕ, ∃ t : ℝ, N ≤ n → p n t := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨t,ht⟩ := hN n hn; exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose t ht using h
  exact ⟨t,eventually_atTop.mpr ⟨N,ht⟩⟩

end Bianchi32.Free

namespace Bianchi32.Flight
open BianchiZero BianchiAttractor Set Filter Transport Free Chamber
open scoped Topology

theorem enter : Enter := by
  intro d T L Y P i h H ha hc hr hp hi hh hsep
  let a := fun n => arrival (d n) i (L n-1)
  have hcut : Tendsto (fun n => (L n-1)/T n) atTop (𝓝 0) := by
    simpa only [sub_div,sub_zero] using H.small.sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop H.top)
  have ha' : Tendsto (fun n => a n / T n) atTop (𝓝 h) := limit_arrival ha hr hi hh hcut
  have heq : ∀ᶠ n in atTop, coord i (prediction (d n) (a n)) = L n - 1 := by
    filter_upwards [(limit_vel ha hr i).eventually (gt_mem_nhds hi)] with n hn
    exact arrival_eq _ _ (ne_of_lt hn)
  have hf : ∀ᶠ n in atTop, Within (d n) (L n / 2) (a n) := by
    apply eventually_clear H hc ha'
    apply eventually_walls
    intro j
    by_cases hj : j = i
    · subst j
      filter_upwards [heq,H.cut.eventually (eventually_ge_atTop 4)] with n he hL
      linarith
    · filter_upwards [limit_above H (limit_prediction ha hr ha' j) (hsep j hj),
        H.cut.eventually (eventually_ge_atTop 2)] with n hb hL
      linarith
  have hex : ∀ᶠ n in atTop, ∃ t ∈ Icc 0 (a n),
      coord i (walls (orbit (d n).val t)) = L n := by
    filter_upwards [hc,heq,hf,limit_nonneg H hp ha',
      (limit_error H ha').eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
        with n hc he hf hn he'
    exact crossing hn (hc i) hf he' he
  obtain ⟨t,ht⟩ := eventual_select hex
  have hs : ∀ᶠ n in atTop, t n ∈ Icc 0 (a n) := ht.mono fun _ h => h.1
  have hit : ∀ᶠ n in atTop, coord i (walls (orbit (d n).val (t n))) = L n :=
    ht.mono fun _ h => h.2
  have hl := limit_hit H ha hr hi hh ha' hf hs hit
  refine ⟨t,hl,limit_within H ha hr hl (hs.mono fun _ h => h.1) ?_,hit⟩
  filter_upwards [hf,hs] with n hf hs
  exact hf.mono hs.2

end Bianchi32.Flight
