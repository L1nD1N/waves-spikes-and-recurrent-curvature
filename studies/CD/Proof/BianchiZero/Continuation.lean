module
public import BianchiZero.Basic
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Continuation on a compact invariant set
A patch is a solution on an open interval. We glue patches by uniqueness.
No assumption of global existence is made. -/
noncomputable section
namespace BianchiZero
open Set Filter Metric
open scoped Topology NNReal

lemma propagate {S : Set ℝ} (hS : IsPreconnected S) (p : ℝ → Prop)
    (h : ∀ s ∈ S, ∀ᶠ u in 𝓝 s, p s ↔ p u) {a : ℝ} (ha : a ∈ S) (hp : p a) :
    ∀ b ∈ S, p b := by
  intro b hb
  exact (hS.induction₂ (fun s t => p s ↔ p t)
    (fun s hs => (h s hs).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ _ _ h₁ => h₁.symm) ha hb).mp hp

lemma scalar_zero {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    {f b : ℝ → ℝ} (hb : ∀ s ∈ S, ContinuousAt b s)
    (hf : ∀ s ∈ S, HasDerivAt f (b s*f s) s)
    {a : ℝ} (ha : a ∈ S) (hz : f a = 0) : ∀ s ∈ S, f s = 0 := by
  refine propagate hc (fun s => f s = 0) ?_ ha hz
  intro s hs
  by_cases h : f s = 0
  · have he : f =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      let K : ℝ≥0 := ⟨|b s|+1, by positivity⟩
      apply ODE_solution_unique_of_eventually (s := fun _ => Set.univ)
        (K := K) (v := fun t x => b t*x) _ _ _ h
      · have hk : ∀ᶠ t in 𝓝 s, |b t| < |b s|+1 :=
          (hb s hs).abs.eventually (gt_mem_nhds (by linarith))
        filter_upwards [hk] with y hy
        apply LipschitzWith.lipschitzOnWith
        apply LipschitzWith.of_dist_le_mul
        intro u v
        simp only [Real.dist_eq, ← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
      · filter_upwards [ho.mem_nhds hs] with t ht using ⟨hf t ht, mem_univ _⟩
      · exact Eventually.of_forall fun t => ⟨by simpa using hasDerivAt_const t (0 : ℝ),mem_univ _⟩
    exact he.mono fun _ hy => iff_of_true h hy
  · exact ((hf s hs).continuousAt.eventually_ne h).mono fun _ hy => iff_of_false h hy

namespace Continuation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {S T : Set ℝ} {f g : ℝ → E}

def Sol (F : E → E) (S : Set ℝ) (f : ℝ → E) : Prop :=
  ∀ s ∈ S, HasDerivAt f (F (f s)) s

lemma agree (hF : ContDiff ℝ 1 F) (ho : IsOpen S) (hc : IsPreconnected S)
    (hf : Sol F S f) (hg : Sol F S g) {a : ℝ} (ha : a ∈ S) (he : f a = g a) :
    EqOn f g S := by
  suffices ∀ b ∈ S, f b = g b from fun b hb => this b hb
  refine propagate hc (fun s => f s = g s) ?_ ha he
  intro s hs
  have cf := (hf s hs).continuousAt
  have cg := (hg s hs).continuousAt
  by_cases h : f s = g s
  · obtain ⟨K,U,hU,hK⟩ := (hF.contDiffAt (x := f s)).exists_lipschitzOnWith
    have hu : U ∈ 𝓝 (g s) := h ▸ hU
    have hh : f =ᶠ[𝓝 s] g := by
      refine ODE_solution_unique_of_eventually (v := fun _ => F) (s := fun _ => U)
        (Eventually.of_forall fun _ => hK) ?_ ?_ h
      · filter_upwards [ho.mem_nhds hs,cf hU] with t ht hu' using ⟨hf t ht,hu'⟩
      · filter_upwards [ho.mem_nhds hs,cg hu] with t ht hu' using ⟨hg t ht,hu'⟩
    exact hh.mono fun _ hy => iff_of_true h hy
  · have hh := (cf.sub cg).eventually_ne (sub_ne_zero.mpr h)
    exact hh.mono fun y hy => iff_of_false h (sub_ne_zero.mp hy)

lemma overlap (hF : ContDiff ℝ 1 F)
    (oS : IsOpen S) (cS : IsPreconnected S) (oT : IsOpen T) (cT : IsPreconnected T)
    (hf : Sol F S f) (hg : Sol F T g) {a : ℝ} (ha : a ∈ S) (ha' : a ∈ T)
    (he : f a = g a) : EqOn f g (S ∩ T) :=
  agree hF (oS.inter oT) (cS.ordConnected.inter cT.ordConnected).isPreconnected
    (fun t h => hf t h.1) (fun t h => hg t h.2) ⟨ha,ha'⟩ he

variable [CompleteSpace E]

lemma uniform (hF : ContDiff ℝ 1 F) {K : Set E} (hc : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ f : ℝ → E, f 0 = x ∧ Sol F (Ioo (-ε) ε) f := by
  refine hc.induction_on (p := fun W => ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ W, ∃ f : ℝ → E, f 0 = x ∧ Sol F (Ioo (-ε) ε) f) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun _ h => False.elim h⟩
  · rintro S T h ⟨ε,hε,H⟩
    exact ⟨ε,hε,fun x hx => H x (h hx)⟩
  · rintro S T ⟨ε,hε,H⟩ ⟨δ,hδ,J⟩
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    rintro x (hx|hx)
    · obtain ⟨γ,h0,hγ⟩ := H x hx
      exact ⟨γ,h0,fun t ht => hγ t (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
        (min_le_left _ _) ht)⟩
    · obtain ⟨γ,h0,hγ⟩ := J x hx
      exact ⟨γ,h0,fun t ht => hγ t (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
        (min_le_right _ _) ht)⟩
  · intro x _
    obtain ⟨r,hr,ε,hε,H⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),ε,hε,?_⟩
    simpa [Sol] using H

def Reach (F : E → E) (x : E) (s : ℝ) : Prop :=
  ∃ (S : Set ℝ) (f : ℝ → E), IsOpen S ∧ IsPreconnected S ∧ 0 ∈ S ∧ s ∈ S ∧
    f 0 = x ∧ Sol F S f

def Trapped (F : E → E) (K : Set E) : Prop :=
  ∀ (S : Set ℝ) (f : ℝ → E), IsOpen S → IsPreconnected S → 0 ∈ S →
    f 0 ∈ K → Sol F S f → ∀ t ∈ S, f t ∈ K

lemma global_solution (hF : ContDiff ℝ 1 F) {K : Set E} (hc : IsCompact K)
    (hinv : Trapped F K) {x : E} (hx : x ∈ K) :
    ∃ f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (F (f t)) t := by
  classical
  obtain ⟨ε,hε,H⟩ := uniform hF hc
  have h0 : Reach F x 0 := by
    obtain ⟨γ,he,hγ⟩ := H x hx
    exact ⟨_,γ,isOpen_Ioo,isPreconnected_Ioo,⟨neg_lt_zero.mpr hε,hε⟩,
      ⟨neg_lt_zero.mpr hε,hε⟩,he,hγ⟩
  have ext : ∀ s t : ℝ, |t-s| < ε → Reach F x s → Reach F x t := by
    rintro s t hst ⟨S,f,oS,cS,hS,hs,hf,hsol⟩
    obtain ⟨g,hg,hsol'⟩ := H (f s) (hinv S f oS cS hS (by rwa [hf]) hsol s hs)
    let T := Ioo (s-ε) (s+ε)
    let q := fun u => g (u-s)
    have hT : s ∈ T := ⟨by linarith, by linarith⟩
    have ht : t ∈ T := by
      obtain ⟨hl,hr⟩ := abs_lt.mp hst
      exact ⟨by linarith,by linarith⟩
    have hq : Sol F T q := by
      rintro u ⟨hu,hu'⟩
      have hu0 : u-s ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      simpa [q, Function.comp_def] using
        (hsol' (u-s) hu0).scomp u ((hasDerivAt_id' u).sub_const s)
    have he := overlap hF oS cS isOpen_Ioo isPreconnected_Ioo hsol hq hs hT
      (by simp [q,hg])
    let p : ℝ → E := fun u => if u ∈ S then f u else q u
    refine ⟨S ∪ T,p,oS.union isOpen_Ioo,cS.union s hs hT isPreconnected_Ioo,
      Or.inl hS,Or.inr ht,by simp [p,hS,hf],?_⟩
    rintro u (hu|hu)
    · have hp : p =ᶠ[𝓝 u] f := by
        filter_upwards [oS.mem_nhds hu] with v hv using ite_eq_left hv
      rw [hp.self_of_nhds]
      exact (hsol u hu).congr_of_eventuallyEq hp
    · have hp : p =ᶠ[𝓝 u] q := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
        exact ite_eq_right_iff.mpr fun h => he ⟨h,hv⟩
      rw [hp.self_of_nhds]
      exact (hq u hu).congr_of_eventuallyEq hp
  have all : ∀ t, Reach F x t := by
    suffices ∀ t ∈ (Set.univ : Set ℝ), Reach F x t from fun t => this t trivial
    refine propagate isPreconnected_univ (Reach F x) ?_ (mem_univ _) h0
    intro s _
    filter_upwards [ball_mem_nhds s hε] with t ht
    rw [mem_ball, Real.dist_eq] at ht
    exact ⟨ext s t ht,ext t s (by rwa [abs_sub_comm])⟩
  unfold Reach at all
  choose S f oS cS hS ht he hs using all
  refine ⟨fun t => f t t,he 0,?_⟩
  intro t
  apply (hs t t (ht t)).congr_of_eventuallyEq
  filter_upwards [(oS t).mem_nhds (ht t)] with u hu
  exact overlap hF (oS u) (cS u) (oS t) (cS t) (hs u) (hs t)
    (hS u) (hS t) ((he u).trans (he t).symm) ⟨ht u,hu⟩

end Continuation
end BianchiZero
