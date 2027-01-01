module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

namespace Repeated

open Set Filter Metric
open scoped NNReal Topology Matrix.Norms.Operator

/-! A propagator on the entire real line for a continuous matrix coefficient.
Each closed interval has its own finite Lipschitz bound. -/

/- The compact-interval argument is adapted from Transition.InterfaceExist
in the single-transition project. It uses no Hilbert space structure. -/
section Algebra
variable {R : Type*} [NormedRing R] [NormedSpace ℝ R] [CompleteSpace R]
variable {A : ℝ → R} {a b c K : ℝ}

private theorem short_solution (x : R) (hab : a ≤ b) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hsmall : 2 * K * (b - a) ≤ 1) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  let k : ℝ≥0 := ⟨K, hK⟩
  let r : ℝ≥0 := ⟨‖x‖, norm_nonneg _⟩
  let L : ℝ≥0 := ⟨K * (2 * ‖x‖), mul_nonneg hK (mul_nonneg zero_le_two (norm_nonneg _))⟩
  let t₀ : Icc a b := ⟨a, le_rfl, hab⟩
  have hp : IsPicardLindelof (fun t y => A t * y) t₀ x r 0 L k := by
    constructor
    · intro t ht
      apply lipschitzOnWith_iff_dist_le_mul.mpr
      intro y _ z _
      rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hn t ht) (norm_nonneg _))
    · intro y _
      exact hA.mul continuousOn_const
    · intro t ht y hy
      rw [mem_closedBall, dist_eq_norm] at hy
      have hy' : ‖y‖ ≤ 2 * ‖x‖ := by
        change ‖y - x‖ ≤ ‖x‖ at hy
        linarith only [norm_le_norm_sub_add y x, hy]
      exact (norm_mul_le _ _).trans (mul_le_mul (hn t ht) hy' (norm_nonneg _) hK)
    · change K * (2 * ‖x‖) * max (b - a) (a - a) ≤ ‖x‖ - (0 : ℝ≥0)
      rw [sub_self, max_eq_left (sub_nonneg.mpr hab), NNReal.coe_zero, sub_zero]
      linarith only [mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)]
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

omit [CompleteSpace R] in
private theorem join_solution {u v : ℝ → R} (hac : a ≤ c) (hcb : c ≤ b) (hc : v c = u c)
    (hu : ∀ t ∈ Icc a c, HasDerivWithinAt u (A t * u t) (Icc a c) t)
    (hv : ∀ t ∈ Icc c b, HasDerivWithinAt v (A t * v t) (Icc c b) t) :
    ∃ w : ℝ → R, w a = u a ∧ w c = v c ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt w (A t * w t) (Icc a b) t := by
  let w (t : ℝ) := if t ≤ c then u t else v t
  have hl : EqOn w u (Icc a c) := fun _ h => ite_eq_left h.2
  have hr : EqOn w v (Icc c b) := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact (ite_eq_left le_rfl).trans hc.symm
    · exact ite_eq_right h.not_ge
  have left (t) (ht : t ∈ Icc a c) :
      HasDerivWithinAt w (A t * w t) (Icc a c) t := by
    rw [hl ht]
    exact (hu t ht).congr (fun _ hx => hl hx) (hl ht)
  have right (t) (ht : t ∈ Icc c b) :
      HasDerivWithinAt w (A t * w t) (Icc c b) t := by
    rw [hr ht]
    exact (hv t ht).congr (fun _ hx => hr hx) (hr ht)
  refine ⟨w, hl ⟨le_rfl, hac⟩, hr ⟨le_rfl, hcb⟩, ?_⟩
  intro t ht
  rcases lt_trichotomy t c with h|rfl|h
  · apply (left t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)]
      with s hs hs' using ⟨hs.1, le_of_lt hs'⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb]
    exact (left _ ⟨hac, le_rfl⟩).union (right _ ⟨le_rfl, hcb⟩)
  · apply (right t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)]
      with s hs hs' using ⟨le_of_lt hs', hs.2⟩

private theorem solution_steps (n : ℕ) (x : R) (hab : a ≤ b) (hK : 0 ≤ K)
    (hA : ContinuousOn A (Icc a b)) (hn : ∀ t ∈ Icc a b, ‖A t‖ ≤ K)
    (hl : 2 * K * (b - a) ≤ n + 1) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  induction n generalizing a b x with
  | zero =>
    exact short_solution x hab hK hA hn (by simpa using hl)
  | succ n ih =>
    let c := (a + b) / 2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    have h₁ : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
    have h₂ : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
    rw [Nat.cast_succ] at hl
    have h₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    obtain ⟨u, hu, du⟩ := ih x hac (hA.mono h₁) (fun t ht => hn t (h₁ ht))
      (by unfold c; linarith only [hl, h₀])
    obtain ⟨v, hv, dv⟩ := ih (u c) hcb (hA.mono h₂) (fun t ht => hn t (h₂ ht))
      (by unfold c; linarith only [hl, h₀])
    obtain ⟨w, hw, _, dw⟩ := join_solution hac hcb hv du dv
    exact ⟨w, hw.trans hu, dw⟩

/-- A noncommutative linear IVP on a finite interval, with derivatives
within the interval at both endpoints. -/
private theorem exists_mul_solution (x : R) (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) :
    ∃ u : ℝ → R, u a = x ∧ ∀ t ∈ Icc a b, HasDerivWithinAt u (A t * u t) (Icc a b) t := by
  obtain ⟨K, hn⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hK := (norm_nonneg _).trans (hn a ⟨le_rfl, hab⟩)
  obtain ⟨n, hl⟩ := exists_nat_gt (2 * K * (b - a))
  exact solution_steps n x hab hK hA hn (hl.le.trans (le_add_of_nonneg_right zero_le_one))

end Algebra

section Algebra

variable {E : Type*} [NormedRing E] [NormedSpace ℝ E]
variable {A F G : ℝ → E} {s a b : ℝ}

private theorem agree (ha : Continuous A) (hs : s ∈ Ioo a b)
    (df : ∀ t ∈ Ioo a b, HasDerivAt F (A t * F t) t)
    (dg : ∀ t ∈ Ioo a b, HasDerivAt G (A t * G t) t)
    (he : F s = G s) : EqOn F G (Ioo a b) := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ha.continuousOn
  have hc := (norm_nonneg _).trans (hK s (Ioo_subset_Icc_self hs))
  apply ODE_solution_unique_of_mem_Ioo (v := fun t x => A t * x)
    (s := fun _ => univ) (K := ⟨K,hc⟩) _ hs
    (fun t ht => ⟨df t ht,mem_univ _⟩) (fun t ht => ⟨dg t ht,mem_univ _⟩) he
  intro t ht
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro x _ y _
  rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (hK t (Ioo_subset_Icc_self ht)) (norm_nonneg _))

variable [CompleteSpace E]

private theorem slab (ha : Continuous A) (x : E) (h₁ : a < s) (h₂ : s < b) :
    ∃ F : ℝ → E, F s = x ∧ ∀ t ∈ Ioo a b, HasDerivAt F (A t * F t) t := by
  obtain ⟨f,hf,df⟩ := exists_mul_solution x (neg_le_neg h₁.le)
    ((ha.comp continuous_neg).neg.continuousOn)
  obtain ⟨g,hg,dg⟩ := exists_mul_solution x h₂.le ha.continuousOn
  have left (t) (ht : t ∈ Icc a s) :
      HasDerivWithinAt (f ∘ Neg.neg) (A t * f (-t)) (Icc a s) t := by
    have hm : MapsTo Neg.neg (Icc a s) (Icc (-s) (-a)) :=
      fun _ hu => ⟨neg_le_neg hu.2,neg_le_neg hu.1⟩
    have d := (df (-t) (hm ht)).scomp t (hasDerivAt_neg t).hasDerivWithinAt hm
    simpa only [Pi.neg_apply,Function.comp_apply,neg_neg,neg_mul,neg_smul,one_smul] using d
  obtain ⟨w,_,hw,dw⟩ := join_solution (u := f ∘ Neg.neg) h₁.le h₂.le
    (hg.trans hf.symm) left dg
  exact ⟨w,hw.trans hg,fun t ht =>
    (dw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private theorem entire (ha : Continuous A) (x : E) (s : ℝ) :
    ∃ F : ℝ → E, F s = x ∧ ∀ t, HasDerivAt F (A t * F t) t := by
  have hs (r : ℝ) (hr : 0 < r) : s ∈ Ioo (s-r) (s+r) :=
    ⟨sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩
  choose g hg dg using fun r hr => slab ha x (hs r hr).1 (hs r hr).2
  have common (r u : ℝ) (hr : 0 < r) (hu : 0 < u) (hle : r ≤ u) :
      EqOn (g r hr) (g u hu) (Ioo (s-r) (s+r)) := by
    have hsub : Ioo (s-r) (s+r) ⊆ Ioo (s-u) (s+u) :=
      Ioo_subset_Ioo (sub_le_sub_left hle _) (add_le_add_right hle _)
    exact agree ha (hs r hr) (dg r hr) (fun t ht => dg u hu t (hsub ht))
      ((hg r hr).trans (hg u hu).symm)
  let r (t : ℝ) := |t-s| + 1
  have hp (t) : 0 < r t := by unfold r; positivity
  have hm (t) : t ∈ Ioo (s - r t) (s + r t) := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (show |t-s| < r t from lt_add_one _)
    constructor <;> linarith
  refine ⟨fun t => g (r t) (hp t) t,hg _ _,fun t => ?_⟩
  apply (dg (r t) (hp t) t (hm t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (hm t)] with u hu
  rcases le_total (r u) (r t) with h|h
  · exact common _ _ (hp u) (hp t) h (hm u)
  · exact (common _ _ (hp t) (hp u) h hu).symm

end Algebra

/-- The fundamental matrix based at any real time exists on the whole real axis. -/
theorem fundamental (A : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (ha : Continuous A) (s : ℝ) :
    ∃ F : ℝ → Matrix (Fin 4) (Fin 4) ℂ, F s = 1 ∧
      ∀ t, HasDerivAt F (A t * F t) t :=
  entire ha 1 s

/-- Two matrix solutions agreeing at a single time agree everywhere. -/
theorem fundamental_unique {A F G : ℝ → Matrix (Fin 4) (Fin 4) ℂ}
    (ha : Continuous A) {s : ℝ} (he : F s = G s)
    (df : ∀ t, HasDerivAt F (A t * F t) t)
    (dg : ∀ t, HasDerivAt G (A t * G t) t) : F = G := by
  funext t
  have hs : s ∈ Ioo (min s t - 1) (max s t + 1) :=
    ⟨(sub_one_lt _).trans_le (min_le_left _ _),(le_max_left _ _).trans_lt (lt_add_one _)⟩
  have ht : t ∈ Ioo (min s t - 1) (max s t + 1) :=
    ⟨(sub_one_lt _).trans_le (min_le_right _ _),(le_max_right _ _).trans_lt (lt_add_one _)⟩
  exact agree ha hs (fun u _ => df u) (fun u _ => dg u) he ht

end Repeated

