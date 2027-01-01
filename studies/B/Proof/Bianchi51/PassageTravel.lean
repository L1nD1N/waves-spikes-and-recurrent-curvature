module
public import Bianchi51.PassageField

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Bianchi32.Flight Set Filter
open BianchiZero BianchiAttractor Bianchi32.Free Bianchi32.Flight.TrueFrame
open Bianchi32.Flight.Passage
open BianchiPast (Sector)
open scoped Topology

namespace Traversal

/-! The previous asymptotic passage theorem supplies a small *signed*
elapsed time. A lower bound on normal acceleration fixes the sign.
Working first on the interval of absolute radius |b| treats that point
before using any one-sided estimates. -/

variable {i : Wall} {d : ℕ → Data} {T L b : ℕ → ℝ} {Y P : W}

theorem budget (H : Scales T L) (hb : Tendsto (fun n => b n / T n) atTop (𝓝 0)) :
    Tendsto (fun n => err (L n)*|b n|) atTop (𝓝 0) := by
  have hh := (((H.rapid 1).mul (H.rapid 0)).mul hb.abs).const_mul 64
  rw [zero_mul,zero_mul,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [H.top.eventually (eventually_gt_atTop 0)] with n hn
  simp only [pow_one,pow_zero,one_mul,err,tiny,show -2 * L n = -L n + -L n by ring,
    Real.exp_add,abs_div,abs_of_pos hn]
  field_simp

theorem passive_radius (H : Scales T L) (ha : AtRay d T Y P)
    (hy : ∀ j : Wall, j ≠ i → 0 < coord j Y)
    (hb : Tendsto (fun n => b n / T n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ t : ℝ, |t| ≤ |b n| → Far i (L n) (orbit (d n).val t) := by
  have h : Tendsto (fun n => |b n| / T n) atTop (𝓝 0) := by
    have hh := hb.abs
    rw [abs_zero] at hh
    refine hh.congr' ?_
    filter_upwards [H.top.eventually (eventually_gt_atTop 0)] with n hn
    rw [abs_div,abs_of_pos hn]
  have hh : ∀ᶠ n in atTop, ∀ j : Wall, j ≠ i →
      L n ≤ coord j (walls (orbit (d n).val 0)) - 12 * |b n| := by
    apply eventually_walls
    intro j
    by_cases hj : j = i
    · exact .of_forall fun _ hne => (hne hj).elim
    have hu := (ha.logs j).sub (h.const_mul 12)
    rw [mul_zero,sub_zero] at hu
    have hv := limit_above H
      (y := fun n => coord j (walls (orbit (d n).val 0)) - 12 * |b n|)
      (by simpa only [sub_div,mul_div_assoc] using hu) (hy j hj)
    exact hv.mono fun _ hn _ => hn
  filter_upwards [hh] with n hn t ht j hj
  linarith only [ht,hn j hj,(abs_le.mp (wall_change (d n) j t)).1]

theorem forward {e : Data} {B M : ℝ}
    (hf : ∀ t : ℝ, |t| ≤ |B| → Far i M (orbit e.val t))
    (hinc : coord i (vel (orbit e.val 0)) + 2*(err M*|B|) <
      coord i (vel (orbit e.val B))) : 0 < B := by
  by_contra! h
  rcases h.eq_or_lt with h|h
  · subst B
    simp at hinc
  obtain ⟨s,hs,he⟩ := secant (vel_deriv i e) h
  have hh : |s| ≤ |B| := by
    rw [abs_of_neg hs.2,abs_of_neg h]
    exact neg_le_neg hs.1.le
  have hl := normal_lower (sector e s) (hf s hh)
  rw [abs_of_neg h] at hinc
  linarith only [hinc,he,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr h.le)]

theorem crossing {e : Data} {B M target : ℝ}
    (hf : ∀ t : ℝ, |t| ≤ |B| → Far i M (orbit e.val t))
    (hinc : coord i (vel (orbit e.val 0)) + 2*(err M*|B|) < target)
    (hout : target < coord i (vel (orbit e.val B))) :
    ∃ t ∈ Icc 0 B, coord i (vel (orbit e.val t)) = target ∧
      Far i M (orbit e.val t) ∧
      |conserved i (orbit e.val t 0) (orbit e.val t 1) -
        conserved i (orbit e.val 0 0) (orbit e.val 0 1)| ≤ err M * |B| := by
  have hp := forward hf (hinc.trans hout)
  have hc : Continuous (fun t => coord i (vel (orbit e.val t))) :=
    continuous_iff_continuousAt.mpr fun t => (vel_deriv i e t).continuousAt
  have h0 := mul_nonneg (err_pos M).le (abs_nonneg B)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hp.le hc.continuousOn
    (show target ∈ Icc (coord i (vel (orbit e.val 0))) (coord i (vel (orbit e.val B)))
      from ⟨by linarith only [hinc,h0],hout.le⟩)
  have hs : ∀ s ∈ Icc 0 t, Far i M (orbit e.val s) := by
    intro s hh
    apply hf
    rw [abs_of_nonneg hh.1,abs_of_pos hp]
    exact hh.2.trans ht.2
  exact ⟨t,ht,he,hs t ⟨ht.1,le_rfl⟩,(conserved_change ht.1 hs).trans
    (mul_le_mul_of_nonneg_left (ht.2.trans (le_abs_self B)) (err_pos M).le)⟩

theorem crossings (H : Scales T L) (ha : AtRay d T Y P) (hr : Regular P)
    (hr' : Regular (unitDir (reflect i P))) (hi : coord i P < 0)
    (hy : ∀ j : Wall, j ≠ i → 0 < coord j Y)
    (hb : Tendsto (fun n => b n / T n) atTop (𝓝 0))
    (hout : AtRay (fun n => advance (d n) (b n)) T Y (unitDir (reflect i P)))
    {r : ℝ} (h : r ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ n in atTop, ∃ t ∈ Icc 0 (b n),
      coord i (vel (orbit (d n).val t)) =
        (1-r)*coord i P + r*coord i (unitDir (reflect i P)) ∧
      Far i (L n) (orbit (d n).val t) ∧
      |conserved i (orbit (d n).val t 0) (orbit (d n).val t 1) -
        conserved i (orbit (d n).val 0 0) (orbit (d n).val 0 1)| ≤ err (L n) * |b n| := by
  let u := (1-r)*coord i P + r*coord i (unitDir (reflect i P))
  have hg := hi.trans (reflected_positive hr hr' hi)
  have he : coord i P < u := by
    unfold u
    linarith only [mul_lt_mul_of_pos_left hg h.1]
  have hu : u < coord i (unitDir (reflect i P)) := by
    unfold u
    linarith only [mul_lt_mul_of_pos_left hg (sub_pos.mpr h.2)]
  have he' := (limit_vel ha hr i).add ((budget H hb).const_mul 2)
  rw [mul_zero,add_zero] at he'
  have hu' := limit_vel hout hr' i
  simp only [run_advance,add_zero] at hu'
  filter_upwards [passive_radius H ha hy hb,he'.eventually_lt_const he,
    hu'.eventually_const_lt hu] with n hn h1 h2
  exact crossing hn h1 h2

end Traversal
end Bianchi51
