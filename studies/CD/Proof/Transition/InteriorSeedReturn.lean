module
public import Transition.InteriorSeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.InteriorSeed
open Filter Set Tilt
open scoped Topology

/-! # Arbitrary centered returns

This argument does not assume b = r or d = dRef m. On the positive-n
branch bounded away from zero, the two constraints recover the missing
smallness of b and convergence of n to its target. -/

structure Centered (m : ℝ) (q : VI) : Prop where
  gauss : q.G = 0
  momentum : q.momentum = 0
  center : q.x = -1
  anonneg : 0 ≤ q.a
  branch : nRef m/2 ≤ q.n

variable {m ε : ℝ} {q : VI}

theorem Candidate.centered (h : Candidate m ε q) : Centered m q :=
  ⟨h.gauss,h.momentum,h.center,h.apos.le,h.n_lower⟩

theorem Centered.budget_nonneg (h : Centered m q) : 0 ≤ budget m q := by
  have ha := h.anonneg
  unfold budget
  positivity

theorem Centered.b_bound (h : Centered m q) (hm : 0 < m) :
    0 ≤ q.b ∧ q.b ≤ q.a/nRef m := by
  have hp := nRef_pos hm
  have hn := h.branch
  have hn' : 0 < q.n := by linarith
  have hb : 2*q.b*q.n = q.a := by
    have H := h.momentum
    rw [VI.momentum,h.center] at H
    linear_combination H
  have hb' : 0 ≤ q.b := by
    rw [show q.b = q.a/(2*q.n) from (eq_div_iff (by positivity)).mpr (by rw [←hb]; ring)]
    exact div_nonneg h.anonneg (by positivity)
  refine ⟨hb',(le_div_iff₀ hp).mpr ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hn hb']

theorem Centered.n_sq (h : Centered m q) :
    q.n^2 = q.d*(3-q.d)/3 - q.r^2 - q.b^2 - q.a^2 := by
  have H := h.gauss
  rw [VI.G,h.center,VI.z] at H
  linear_combination H/3

theorem close_of_budget_tendsto {α : Type*} {l : Filter α} {Q : α → VI}
    (hm : 0 < m) (hε : 0 < ε) (h : ∀ᶠ i in l, Centered m (Q i))
    (hB : Tendsto (fun i => budget m (Q i)) l (𝓝 0)) :
    ∀ᶠ i in l, Close m ε (Q i) := by
  have hx : Tendsto (fun i => (Q i).x) l (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (h.mono fun _ H => H.center.symm)
  have hd : Tendsto (fun i => (Q i).d) l (𝓝 (dRef m)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hB
    filter_upwards [h] with i hi
    rw [Real.norm_eq_abs,budget]
    linarith [hi.anonneg,sq_nonneg (Q i).r]
  have ha : Tendsto (fun i => (Q i).a) l (𝓝 0) := by
    refine squeeze_zero' (h.mono fun _ H => H.anonneg) ?_ hB
    filter_upwards with i
    unfold budget
    linarith [abs_nonneg ((Q i).d-dRef m),sq_nonneg (Q i).r]
  have hr : Tendsto (fun i => (Q i).r^2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _) ?_ hB
    filter_upwards [h] with i hi
    unfold budget
    linarith [hi.anonneg,abs_nonneg ((Q i).d-dRef m)]
  have hb : Tendsto (fun i => (Q i).b) l (𝓝 0) := by
    have H := ha.div_const (nRef m)
    rw [zero_div] at H
    exact squeeze_zero' (h.mono fun _ hi => (hi.b_bound hm).1)
      (h.mono fun _ hi => (hi.b_bound hm).2) H
  have hn : Tendsto (fun i => (Q i).n^2) l (𝓝 (nRef m ^ 2)) := by
    have H := ((((hd.mul ((tendsto_const_nhds (x := (3 : ℝ))).sub hd)).div_const 3).sub hr).sub
      (hb.pow 2)).sub (ha.pow 2)
    rw [nRef_sq]
    refine Tendsto.congr' (h.mono fun _ hi => hi.n_sq.symm) ?_
    simpa using! H
  have hn' := hn.sqrt
  rw [Real.sqrt_sq (nRef_pos hm).le] at hn'
  refine close_of_tendsto hx hd hb (hn'.congr' ?_) ha hr hε
  filter_upwards [h] with i hi
  exact Real.sqrt_sq (le_trans (by have := nRef_pos hm; positivity) hi.branch)

/-- One tolerance on the Hubble center controls all four areal errors
for every return on the selected branch. -/
theorem close_of_small_budget (hm : 0 < m) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q : VI, Centered m q → budget m q ≤ δ → Close m ε q := by
  let l := comap (budget m) (𝓝 0) ⊓ 𝓟 {q : VI | Centered m q}
  have h : ∀ᶠ q in l, Centered m q := by
    unfold l
    rw [eventually_inf_principal]
    exact Eventually.of_forall fun _ hq => hq
  have hb : Tendsto (budget m) l (𝓝 0) := tendsto_comap.mono_left inf_le_left
  have hc := close_of_budget_tendsto (Q := fun q => q) hm hε h hb
  unfold l at hc
  rw [eventually_inf_principal,eventually_comap,Metric.eventually_nhds_iff] at hc
  obtain ⟨δ,hδ,H⟩ := hc
  refine ⟨δ/2, by positivity, ?_⟩
  intro q hq hB
  apply H _ q rfl hq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hq.budget_nonneg]
  linarith

end Transition.InteriorSeed
