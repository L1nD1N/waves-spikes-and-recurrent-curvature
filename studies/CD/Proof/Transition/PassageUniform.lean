module
public import Transition.PassageLimit
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set
open scoped Matrix Real Topology

/-! Uniformity on the entire frequency axis at fixed cut length.
The radius of validity is independent of κ, the initial column and the
normalized background. -/

variable {m L ε : ℝ} {b : ℝ → Frame} {x : ℕ → Trial} {f : Ultrafilter ℕ}

def Pivots (a : Base ℝ) : Prop :=
  a.toComplex.U 3 ≠ 0 ∧ a.toComplex.pivot ≠ 0

def Accurate (m L ε : ℝ) (b : ℝ → Frame) (x : Trial) : Prop :=
  Pivots (cut L x (-L)) ∧ Pivots (cut L x L) ∧
  (∀ i j, ‖weightedDiff m L b x (basis j) i‖ < ε) ∧
  (x.k ≤ 1 → ∀ i j, ‖scaledDiff m L b x (basis j) i‖ < ε)

theorem eventually_columns {l : Filter ℕ} {a : ℕ → Coeff → Vec ℂ}
    (hε : 0 < ε) (h : ∀ u, Tendsto (fun n => a n u) l (𝓝 0)) :
    ∀ᶠ n in l, ∀ i j, ‖a n (basis j) i‖ < ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have ht : Tendsto (fun n => a n (basis j) i) l (𝓝 0) :=
    tendsto_pi_nhds.mp (h (basis j)) i
  simpa only [dist_zero_right] using Metric.tendsto_nhds.mp ht ε hε

theorem eventually_accurate (hb : Joint.Basis m b) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ᶠ i in (f : Filter ℕ), Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) (f : Filter ℕ) (𝓝 0)) :
    ∀ᶠ i in (f : Filter ℕ), Accurate m L ε b (x i) := by
  have hc : ∀ᶠ i in (f : Filter ℕ), Clock.Close m m L (x i).η (x i).A (x i).R :=
    h.mono fun _ H => H.near
  have hp := eventually_pivots hb.pos hc hη (left_mem_Icc.mpr (neg_le_self hL))
  have hq := eventually_pivots hb.pos hc hη (right_mem_Icc.mpr (neg_le_self hL))
  have hw := eventually_columns (a := fun n => weightedDiff m L b (x n)) hε
    (weighted_limit hb hL h hη)
  rcases (Ultrafilter.eventually_or (f := f)
    (p := fun i => (x i).k ≤ 1) (q := fun i => 1 < (x i).k)).mp
    (Eventually.of_forall (fun n => le_or_gt (x n).k 1)) with hh|hh
  · have hs := eventually_columns (a := fun n => scaledDiff m L b (x n)) hε
      (scaled_limit hb hL h hη hh)
    filter_upwards [hp,hq,hw,hs] with i A D W S
    exact ⟨A,D,W,fun _ => S⟩
  · filter_upwards [hp,hq,hw,hh] with i A D W K
    exact ⟨A,D,W,fun H => False.elim (K.not_ge H)⟩

theorem uniform_cuts (hb : Joint.Basis m b) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Trial, Fits m L x → x.η ≤ δ → Accurate m L ε b x := by
  by_contra hn
  push Not at hn
  choose x h hx hn' using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  have he : Tendsto (fun n => (x n).η) atTop (𝓝 0) :=
    squeeze_zero (fun n => (h n).near.nonneg) hx tendsto_one_div_add_atTop_nhds_zero_nat
  let f := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨i,hi⟩ := (eventually_accurate hb hL hε (x := x) (f := f)
    (Eventually.of_forall h) (he.mono_left (Ultrafilter.of_le _))).exists
  exact hn' i hi

theorem col_apply (M : Mat) (i j : Fin 4) :
    colored (M *ᵥ basis j) i = (M i j : ℂ) := by
  simp [colored,basis,Matrix.mulVec_single,Matrix.col]

theorem real_triangle {r s : ℝ} {a : ℂ}
    (h₁ : ‖a - (r:ℂ)‖ < ε/2) (h₂ : |r - s| < ε/2) :
    ‖a - (s:ℂ)‖ < ε := by
  have hr : ‖(r:ℂ) - (s:ℂ)‖ < ε/2 := by
    rwa [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (norm_sub_le_norm_sub_add_norm_sub a (r:ℂ) s).trans_lt
    ((add_lt_add h₁ hr).trans_eq (add_halves ε))

theorem weighted_triangle {r s c : ℝ} {a : ℂ}
    (h₁ : ‖c • (a - (r:ℂ))‖ < ε/2) (h₂ : |c • (r - s)| < ε/2) :
    ‖c • (a - (s:ℂ))‖ < ε := by
  have hr : ‖c • a - ((c*r:ℝ):ℂ)‖ < ε/2 := by
    simpa only [smul_sub,Complex.ofReal_mul,Complex.real_smul] using h₁
  have hs : |c*r-c*s| < ε/2 := by simpa only [smul_eq_mul,mul_sub] using h₂
  simpa only [smul_sub,Complex.ofReal_mul,Complex.real_smul] using real_triangle hr hs

end Transition.Passage
