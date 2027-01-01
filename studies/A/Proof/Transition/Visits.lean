module
public import Transition.Instance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Interior
open Filter Set Tilt Gain PhysicalGain InteriorSeed
open scoped Topology Real

/-! No recurrence rate is needed. The trajectory at each index is
given in its own centered chart. The estimates below only select and
restrict those trajectories. They never replace them by new solutions. -/

def entrySpeed (q : VI) := dRef (3/2) / q.d

/-- The selected positive branch, with both interior variables positive. -/
structure Return (q : VI) (a : ℝ → Base ℝ) : Prop where
  centered : Centered (3/2) q
  rpos : 0 < q.r
  apos : 0 < q.a
  value : a 0 = q.base (entrySpeed q)

variable {q : VI} {a : ℝ → Base ℝ} {L : ℝ}

theorem Return.dpos (h : Return q a) : 0 < q.d :=
  (q.timelike h.centered.gauss h.centered.momentum h.rpos.ne').1

theorem Return.cpos (h : Return q a) : 0 < entrySpeed q :=
  div_pos (dRef_pos _) h.dpos

theorem Return.strength (h : Return q a) : 0 < (a 0).N := by
  rw [h.value]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos h.rpos))
    (q.timelike h.centered.gauss h.centered.momentum h.rpos.ne').2

theorem Return.control (h : Return q a) (hL : 0 ≤ L)
    (he : Clock.Evolution L a) (h₀ : InteriorSeed.Close (3/2) (tolerance L) q)
    (hv : |entrySpeed q - 1| ≤ tolerance L) :
    RegularWindow L a ∧ ∃ R, Center L (tolerance L) a R := by
  have hU : ‖(a 0).U - Background.taub (3/2) 0‖ ≤ tolerance L := by
    rw [h.value]
    exact h₀.shear
  have hN : |(a 0).N| ≤ tolerance L := by rw [h.value]; exact h₀.twist
  have hc : |(a 0).c - 1| ≤ tolerance L := by rw [h.value]; exact hv
  have ht : |(a 0).e| ≤ tolerance L := by
    rw [h.value, q.base_e h.cpos.ne', ← q.base_e (c := 1) one_ne_zero]
    exact h₀.tilt
  have hloss : tolerance L * Real.exp (Background.K (3/2)*(L+2)) < 1/2 := by
    unfold tolerance
    rw [div_mul_eq_mul_div, ← Real.exp_add]
    apply lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by linarith)) (by norm_num : (0:ℝ) ≤ 34))
    norm_num
  have hsmall (u) (hu : u ∈ Clock.window L) : |(a u).e| < 1/2 := by
    have H := Clock.center_bound (M := 3/2) (by norm_num) he hU ht hN hc hloss u hu
    rw [Background.model, Background.dist_reference, max_le_iff, max_le_iff, max_le_iff] at H
    refine H.2.1.trans_lt (lt_of_le_of_lt ?_ hloss)
    have hu' := abs_le.mpr (show -(L+2) ≤ u ∧ u ≤ L+2 from hu)
    have hp := tolerance_pos L
    gcongr
  have hs u hu : |(a u).e| < 1 := (hsmall u hu).trans (by norm_num)
  obtain ⟨hC,_,_,_,_,hZ⟩ :=
    q.on_shell h.cpos.ne' h.centered.gauss h.centered.momentum h.rpos.ne'
  have H := he.onShell hL hs h.strength (by rw [h.value]; exact h.cpos)
    (by rw [h.value]; exact hC) (by rw [h.value]; exact hZ)
  obtain ⟨R,hR,hi,dR⟩ := Clock.radius_primitive hL he
    (fun s hu => Background.tilt_margin (hsmall s hu).le)
  exact ⟨fun s hu => ⟨hs s hu,H s hu⟩, R, he, hR.continuousOn, hi,
    fun u hu _ => dR u (Ioo_subset_Icc_self hu), hU, ht, hN, hc⟩

private theorem diagonal {P : ℕ → ℕ → Prop} (h : ∀ n, ∀ᶠ j in atTop, P n j) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ n, P n (k n) := by
  choose t ht using fun n => eventually_atTop.1 (h n)
  let k := Nat.rec (motive := fun _ => ℕ) (t 0) (fun n j => max (t (n+1)) (j+1))
  refine ⟨k, strictMono_nat_of_lt_succ (fun n => ?_), fun n => ht n (k n) ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (k n)) (le_max_right _ _)
  · cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left _ _

/-- A rate-free subsequence theorem on prescribed normalized evolutions.
The last assumption only asks for existence on each *fixed* compact
time interval eventually. No limit of perturbations is assumed. -/
theorem along_returns {Q : ℕ → VI} {A : ℕ → ℝ → Base ℝ} {D : ℕ → ℝ}
    (hD : ∀ n, 0 ≤ D n) (hl : Tendsto D atTop atTop)
    (h : ∀ᶠ j in atTop, Return (Q j) (A j))
    (hb : Tendsto (fun j => budget (3/2) (Q j)) atTop (𝓝 0))
    (he : ∀ n, ∀ᶠ j in atTop, Clock.Evolution (D n) (A j)) :
    ∃ (k : ℕ → ℕ) (R : ℕ → ℝ → ℝ) (U : ℕ → ℝ → Op), StrictMono k ∧
      (∀ n, Return (Q (k n)) (A (k n)) ∧ RegularWindow (D n) (A (k n)) ∧
        Center (D n) (tolerance (D n)) (A (k n)) (R n)) ∧
      Result D (fun n => A (k n)) R U := by
  have hd : Tendsto (fun j => (Q j).d) atTop (𝓝 (dRef (3/2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [h] with j hj
    rw [Real.norm_eq_abs,budget]
    linarith [hj.apos,sq_nonneg (Q j).r]
  have hc : Tendsto (fun j => entrySpeed (Q j)) atTop (𝓝 1) := by
    have H := tendsto_const_nhds (x := dRef (3/2)) |>.div hd (dRef_pos (3/2)).ne'
    rw [div_self (dRef_pos (3/2)).ne'] at H
    exact H
  have hP (n : ℕ) : ∀ᶠ j in atTop, Return (Q j) (A j) ∧ RegularWindow (D n) (A j) ∧
      ∃ R, Center (D n) (tolerance (D n)) (A j) R := by
    have hnear := close_of_budget_tendsto (Q := Q) (m := 3/2) (by norm_num)
      (tolerance_pos (D n)) (h.mono (fun _ hj => hj.centered)) hb
    filter_upwards [h,he n,hnear,Metric.tendsto_nhds.mp hc _ (tolerance_pos (D n))]
      with j hj hE hz hs
    rw [Real.dist_eq] at hs
    exact ⟨hj,hj.control (hD n) hE hz hs.le⟩
  obtain ⟨k,hk,hk'⟩ := diagonal hP
  choose R hR using fun n => (hk' n).2.2
  obtain ⟨U,hU⟩ := gain_of_centers hl hD hR
  exact ⟨k,R,U,hk,fun n => ⟨(hk' n).1,(hk' n).2.1,hR n⟩,hU⟩

end Transition.Interior
