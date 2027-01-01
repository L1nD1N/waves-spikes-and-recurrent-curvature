module
public import Bianchi32.Segments
public import Bianchi32.Approach
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace Bianchi32.Transport
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Aim
open scoped Topology

/-! No independence of the intermediate events is used. Draws for
different final scales need not live on a common probability space. -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {d r : ℝ} {K : ℕ}

theorem taper (hr : 0 ≤ r) (hr' : r < 1) (hd : 0 ≤ d) (K : ℕ) :
    ∑ i ∈ Finset.range (K+1), d*r^min i (K-i) ≤ 2*d/(1-r) := by
  have hh : ∑ i ∈ Finset.range (K+1), d*r^min i (K-i) ≤
      ∑ i ∈ Finset.range (K+1), d*(r^i+r^(K-i)) := by
    refine Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ hd)
    rcases min_choice i (K-i) with h|h
    · rw [h]; exact le_add_of_nonneg_right (by positivity)
    · rw [h]; exact le_add_of_nonneg_left (by positivity)
  have he := Finset.sum_range_reflect (fun j => r^j) (K+1)
  simp only [Nat.add_sub_cancel] at he
  refine hh.trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,he,le_div_iff₀ (by linarith)]
  rw [mul_assoc,add_mul,geom_sum_mul_neg]
  linarith only [mul_nonneg hd (pow_nonneg hr (K+1))]

theorem draw (bad : ℕ → Set Ω) (last : Set Ω)
    (hr : 0 ≤ r) (hr' : r < 1) (hd : 0 ≤ d) (hb : 2*d/(1-r) < 1/4)
    (hbad : ∀ i ≤ K, μ.real (bad i) ≤ d*r^min i (K-i))
    (hlast : μ.real last < 1/4) :
    ∃ x : Ω, x ∉ last ∧ ∀ i ≤ K, x ∉ bad i := by
  let U := ⋃ i ∈ Finset.range (K+1), bad i
  have hu : μ.real U ≤ 2*d/(1-r) :=
    (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum
      (fun i hi => hbad i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).trans
        (taper hr hr' hd K))
  have h : U ∪ last ≠ univ := by
    intro he
    have hh := measureReal_union_le (μ := μ) U last
    rw [he,probReal_univ] at hh
    linarith
  obtain ⟨x,hx⟩ := (ne_univ_iff_exists_notMem _).mp h
  exact ⟨x,fun h => hx (Or.inr h),fun i hi h => hx
    (Or.inl (mem_iUnion₂_of_mem (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)) h))⟩

/-- An outcome space for the finite selection interface. The probability
law is unrestricted. In Sampling the deterministic conclusion of Occ.select
has already been propagated to entire arcs, so a point mass suffices. -/
abbrev Sample := Fin 5 → ℝ

/-- A sufficient finite selection condition for the limiting pencil.
The compact set and the angular bounds precede the choice of K. The
conclusion about arcs is independent of the particular surviving sample.
K counts scales after the fixed initial one. -/
def FiniteWindows (O : Set Data) (E : Set ℝ) : Prop :=
  ∃ (C : Set Center) (A R d r : ℝ), IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
    0 < A ∧ 0 < R ∧ 0 ≤ d ∧ 0 ≤ r ∧ r < 1 ∧ 2*d/(1-r) < 1/4 ∧
    ∀ᶠ K : ℕ in atTop, ∃ (μ : Measure Sample) (bad : ℕ → Set Sample) (last : Set Sample),
      IsProbabilityMeasure μ ∧ (∀ i ≤ K, μ.real (bad i) ≤ d*r^min i (K-i)) ∧
      μ.real last < 1/4 ∧
      ∀ x : Sample, x ∉ last → (∀ i ≤ K, x ∉ bad i) →
        ∃ c ∈ C, Nonempty (Arc O K c A R)

theorem pencil_of_windows {O : Set Data} {E : Set ℝ} (H : FiniteWindows O E) :
    ∃ (c : Center) (r : ℝ), Good E c ∧ 0 < r ∧ Pencil O c r := by
  obtain ⟨C,A,R,d,r,hC,hg,hA,hR,hd,hr,hr',hb,hK⟩ := H
  obtain ⟨j,hj⟩ := eventually_atTop.mp hK
  have hw : ∀ k : ℕ, ∃ c ∈ C, Nonempty (Arc O (j+k) c A R) := by
    intro k
    obtain ⟨μ,bad,last,hμ,hbad,hlast,ha⟩ := hj (j+k) (Nat.le_add_right _ _)
    obtain ⟨x,hx,hx'⟩ := draw bad last hr hr' hd hb hbad hlast
    exact ha x hx hx'
  choose c hc ha using hw
  obtain ⟨c₀,hc₀,φ,hφ,hlim⟩ := hC.tendsto_subseq hc
  have ht : Tendsto (fun n => j+φ n) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hφ.tendsto_atTop
  exact ⟨c₀,R/2,hg _ hc₀,by positivity,limit_pencil hA hR ht hlim (fun n => ha (φ n))⟩

/-- The two analytic interfaces are discharged in the Sampling and
Continuation modules. Sampling is a finite collection of
bounds for the exact flow. Continuation concerns any available angular
pencil with an admissible center, and only finitely many extra reflections
for each k. Neither hypothesis mentions a visit to a finite activation level. -/
def Sampling : Prop :=
  ∀ O : Set Data, IsOpen O → O.Nonempty → ∀ E : Set ℝ, E.Countable → FiniteWindows O E

def Continuation : Prop :=
  ∃ E : Set ℝ, E.Countable ∧ ∀ O : Set Data, IsOpen O → O.Nonempty →
    ∀ (u : Center) (w : ℝ), Good E u → 0 < w → Pencil O u w →
      ∃ a b c d t l r : ℝ, a*d-b*c=1 ∧ 0 < c ∧ l < a/c ∧ a/c < r ∧
        ∀ᶠ k : ℕ in atTop, forward a b c d t k ∈ Ioo l r →
          preimage t k < -2 → Approximable O (preimage t k)

theorem legs (hs : Sampling) (hc : Continuation) : FinalLegs := by
  obtain ⟨E,hE,h⟩ := hc
  intro O ho hn
  obtain ⟨u,w,hu,hw,hp⟩ := pencil_of_windows (hs O ho hn E hE)
  exact h O ho hn u w hu hw hp

theorem topological_reduction (hs : Sampling) (hc : Continuation) :
    (IsGδ (repeats (1/16)) ∧ Dense (repeats (1/16)) ∧ repeats (1/16) ∈ residual Data) ∧
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q} ∈
      residual Data ∧ ¬ BaireInclusion :=
  conclusion_of_legs (legs hs hc)

/-- All conclusions of Theorem 1 on strictly positive data, with the
quantifiers on visits, limit points and arbitrary proposed generic sets. -/
theorem main_of_estimates (hs : Sampling) (hc : Continuation) :
    (∀ N : ℕ, IsOpen (near N) ∧ Dense (near N)) ∧
    IsGδ (⋂ N : ℕ, near N) ∧ Dense (⋂ N : ℕ, near N) ∧
    (∀ d ∈ ⋂ N : ℕ, near N,
      ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q) ∧
    (IsGδ (repeats (1/16)) ∧ Dense (repeats (1/16))) ∧
    (∀ G : Set Data, (∀ d ∈ G, omegaSet (orbit d.val) ⊆ singles) → IsMeagre G) ∧
    ¬ BaireInclusion := by
  have ha := access_of_legs (legs hs hc)
  obtain ⟨⟨hg,hd,_⟩,hm,hf⟩ := topological_reduction hs hc
  refine ⟨fun n => ⟨open_near n,dense_near_of_access ha n⟩,
    IsGδ.iInter (fun n => (open_near n).isGδ),
    dense_iInter_of_isOpen open_near (dense_near_of_access ha),
    fun _ h => limit_near h,⟨hg,hd⟩,?_,hf⟩
  intro G hG
  apply mem_of_superset hm
  rintro d ⟨q,hq,_,hpos⟩ hd'
  have := single_zero (hG d hd' hq)
  linarith

end Bianchi32.Transport
