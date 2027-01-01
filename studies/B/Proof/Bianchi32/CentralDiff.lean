module
public import Bianchi32.CentralPhysical
public import Bianchi32.ScatterSection

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! Uniform terminal charts on actual horizontal families. Neither
angular lift assumes that a principal branch cut is avoided. -/

variable {C : Set Center} {c : Center} {E : Set ℝ} {S : Set ℝ}
  {x z T r : ℝ} {f : ℝ → Data}

theorem Inside.near (h : Inside c T (f x)) (hf : Smooth f x)
    (hu : Free.Above 11 (jet f x).Y)
    (hh : ∀ᶠ y in 𝓝 x, height (jet f y).Y = height (jet f x).Y) :
    ∀ᶠ y in 𝓝 x, Inside c T (f y) := by
  have hc : ContinuousAt (fun y => (c,(view T (f y),(0:ℝ)))) x :=
    continuousAt_const.prodMk ((view_smooth T hf h.clear).continuousAt.prodMk continuousAt_const)
  have he : (c,(view T (f x),(0:ℝ))) ∈ chartDomain :=
    ⟨h.regular.supp,h.regular.ht,h.regular.fwd,h.regular.bwd⟩
  filter_upwards [hc.eventually (domain_open.mem_nhds he),Free.near_above hf hu,hh]
    with y hy hy' hh'
  exact ⟨fun i => (by norm_num : (10:ℝ) ≤ 11-1).trans (hy' i),hh'.trans h.level,
    ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2⟩⟩

/-- Coordinates are functions on the real line. Identities hold on S
and near every point of S at which the level stays fixed. -/
structure Chart (c : Center) (T r : ℝ) (f : ℝ → Data) (S : Set ℝ) (z : ℝ) where
  p : ℝ → ℝ
  q : ℝ → ℝ
  lam : ℝ → ℝ
  center : p z = c 0 ∧ q z = c 1 ∧ lam z = c 2
  diff : ∀ x ∈ S, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧ DifferentiableAt ℝ lam x
  ray : ∀ x ∈ S, RayAt (f x) T (p x) (q x) (lam x) (c 3)
  near : ∀ x ∈ S, (∀ᶠ y in 𝓝 x, height (jet f y).Y = height (jet f x).Y) →
    ∀ᶠ y in 𝓝 x, RayAt (f y) T (p y) (q y) (lam y) (c 3)
  support : ∀ x ∈ S, r*T < (jet f x).j
  pos : ∀ x ∈ S, 0 < lam x
  upper : ∀ x ∈ S, lam x < c 3
  clear : ∀ x ∈ S, Free.Above 11 (jet f x).Y
  smooth : ∀ x ∈ S, Smooth f x
  scale : 1 ≤ T

namespace Chart

variable (A : Chart c T r f S z)

theorem cp : ContinuousOn A.p S :=
  fun x hx => (A.diff x hx).1.continuousAt.continuousWithinAt

theorem cq : ContinuousOn A.q S :=
  fun x hx => (A.diff x hx).2.1.continuousAt.continuousWithinAt

theorem cl : ContinuousOn A.lam S :=
  fun x hx => (A.diff x hx).2.2.continuousAt.continuousWithinAt

theorem within (hx : x ∈ interior S) :
    ∀ᶠ y in 𝓝 x, RayAt (f y) T (A.p y) (A.q y) (A.lam y) (c 3) := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy
  exact A.ray _ hy

theorem sectionJet (hx : x ∈ interior S) :
    SectionJet (jet f x) T (A.p x) (A.q x) (A.lam x) (c 3)
      (deriv A.p x) (deriv A.q x) (deriv A.lam x) := by
  have hx' := interior_subset hx
  obtain ⟨hp,hq,hl⟩ := A.diff x hx'
  exact section_jet (A.smooth x hx') (zero_lt_one.trans_le A.scale) hp hq hl
    (A.within hx) (A.clear x hx')

theorem tangent (hx : x ∈ interior S) (hh : c 3 ≤ 100) :
    deriv A.p x = (jet f x).a * √3 ∧ |deriv A.q x| ≤ 300 * (jet f x).b ∧
    |deriv A.lam x| ≤ 300 * (jet f x).b := by
  have hs := A.sectionJet hx
  exact ⟨hs.recover.1,hs.terminal ((A.upper x (interior_subset hx)).le.trans hh)⟩

end Chart

/-- One radius works for every terminal section with center in C.
The position tolerance is r*T and the physical velocity tolerance is r.
Horizontal level sets need only be known on S. -/
theorem terminal (hc : IsCompact C) (hg : ∀ c ∈ C, Good E c) :
    ∃ r : ℝ, 0 < r ∧ ∀ {c : Center} {T : ℝ} {f : ℝ → Data} {S : Set ℝ} {z : ℝ},
      c ∈ C → 1 ≤ T → z ∈ S → RayAt (f z) T (c 0) (c 1) (c 2) (c 3) →
      (∀ x ∈ S, Smooth f x) → (∀ x ∈ S, Free.Above 11 (jet f x).Y) →
      (∀ x ∈ S, height (jet f x).Y = height (jet f z).Y) →
      (∀ x ∈ S, Physical T r (f x) (f z)) → Nonempty (Chart c T r f S z) := by
  obtain ⟨r,hr,h⟩ := physical_radius hc hg
  refine ⟨r,hr,?_⟩
  intro c T f S z hc' ht hz hR hf hw hl hp
  have ht' := zero_lt_one.trans_le ht
  have hu (x) (hx : x ∈ S) : Free.Above 10 (walls (orbit (f x).val 0)) :=
    fun i => le_trans (by norm_num) (hw x hx i)
  have hi (x) (hx : x ∈ S) := h _ hc' ht hR (hu z hz) (hu x hx) (hl x hx) (hp x hx)
  refine ⟨⟨forward c f,backward c T f,lam T f,center ht' (hg _ hc') (hu z hz) hR,
    ?_,fun x hx => (hi x hx).1.ray ht',?_,?_,fun x hx => (hi x hx).1.regular.pos,
    fun x hx => (hi x hx).1.upper ht',hw,hf,ht⟩⟩
  · intro x hx
    obtain ⟨ha,hb,hc⟩ := (hi x hx).1.smooth (hf x hx)
    exact ⟨ha.differentiableAt one_ne_zero,hb.differentiableAt one_ne_zero,
      hc.differentiableAt one_ne_zero⟩
  · intro x hx hh
    filter_upwards [(hi x hx).1.near (hf x hx) (hw x hx) hh] with y hy
    exact hy.ray ht'
  · intro x hx
    rw [j_scale ht',mul_comm r]
    exact mul_lt_mul_of_pos_left (hi x hx).2 ht'

end Bianchi32.Central.Final
