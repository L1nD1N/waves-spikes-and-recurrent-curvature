module
public import Bianchi32.OccUniform

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

/-! A separated grid of observation times replaces continuous time averaging.
The initial block is compact. Once two images overlap their time difference
is controlled by the escape estimate, so the separated translates are disjoint. -/

variable {O : Set Data} (W : Window O)

def grid (T : ℝ) (i : ℕ) := T + 3*W.C*i

def indices (T : ℝ) : Finset ℕ := Finset.range ⌈T/(30*W.C)⌉₊

lemma Window.Cpos : 0 < W.C := by linarith [W.big]

lemma Window.meas : MeasurableSet W.D := W.compact.measurableSet

lemma Window.finite_sub {A : Set Vec} (h : A ⊆ W.D) : μ A ≠ ∞ :=
  ((measure_mono h).trans_lt W.finite).ne

lemma grid_return {T : ℝ} {i j : ℕ} (hij : i < j) :
    2*W.C < grid W T j - grid W T i := by
  have he : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold grid
  linarith only [W.Cpos,mul_le_mul_of_nonneg_left he W.Cpos.le]

lemma grid_disjoint_ordered {T : ℝ} {i j : ℕ} (hij : i < j) :
    Disjoint (flow (grid W T i) '' W.D) (flow (grid W T j) '' W.D) := by
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hg := grid_return W (T := T) hij
  have hu : flow (grid W T j - grid W T i) y = x := by
    apply flow_injective (grid W T i)
    rw [←flow_add,sub_add_cancel,he]
  have h := W.return_bound (x := y) (s := 0) (t := grid W T j - grid W T i)
    (by simpa using hy) (hu.symm ▸ hx) (by linarith [W.Cpos])
  linarith

lemma grid_disjoint (T : ℝ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (flow (grid W T i) '' W.D) (flow (grid W T j) '' W.D) :=
  h.lt_or_gt.elim (grid_disjoint_ordered W) (fun h => (grid_disjoint_ordered W h).symm)

lemma grid_mem {T : ℝ} {i : ℕ} (h : i ∈ indices W T) :
    T ≤ grid W T i ∧ grid W T i ≤ 11/10 * T := by
  have := W.Cpos
  have hu := (lt_div_iff₀ (by positivity : 0 < 30*W.C)).mp
    (Nat.lt_ceil.mp (Finset.mem_range.mp h))
  unfold grid
  exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩

lemma grid_total {T : ℝ} (ht : 2*W.C ≤ T) {i : ℕ} (hi : i ∈ indices W T)
    {x : Vec} (hx : x ∈ W.D) :
    T/2 ≤ total (stateOf (flow (grid W T i) x)) ∧
    total (stateOf (flow (grid W T i) x)) ≤ 8*T := by
  have hp : 0 < T := by linarith [W.Cpos]
  have H := grid_mem W hi
  have he : grid W T i / T ∈ Icc (1:ℝ) (11/10) :=
    ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr H.2⟩
  rw [stateOf_flow]
  simpa only [div_mul_cancel₀ _ hp.ne'] using W.sample_total hx he ht

/-- No measurability assumptions on the discarded states. The majorant
may be enlarged without changing its outer measure. -/
theorem grid_bound {T M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R) {s : Finset ℕ}
    {b : ℕ → Set Vec} {V : Set Vec}
    (hV : μ V ≤ ENNReal.ofReal R)
    (h : ∀ i ∈ s, ∀ x ∈ b i, x ∈ W.D ∧ flow (grid W T i) x ∈ V ∧
      M ≤ Real.exp (2*Sclock x (grid W T i))) :
    M * ∑ i ∈ s, μ.real (b i) ≤ R := by
  let A (i : ℕ) := W.D ∩ (flow (grid W T i) ⁻¹' toMeasurable μ V) ∩
    {x | M ≤ Real.exp (2*Sclock x (grid W T i))}
  have hh (i : ℕ) : MeasurableSet (A i) :=
    (W.meas.inter ((measurableSet_toMeasurable μ V).preimage
      (continuous_flow _).measurable)).inter (isClosed_le continuous_const
        (continuous_const.mul (continuous_Sclock _)).rexp).measurableSet
  have ha (i : ℕ) : A i ⊆ W.D := fun _ h => h.1.1
  have hb (i : ℕ) (hi : i ∈ s) : b i ⊆ A i := by
    intro x hx
    obtain ⟨hd,hv,hm⟩ := h i hi x hx
    exact ⟨⟨hd,subset_toMeasurable μ V hv⟩,hm⟩
  let F (i : ℕ) := flow (grid W T i) '' A i
  have hd : (s:Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    exact (grid_disjoint W T hij).mono (image_mono (ha i)) (image_mono (ha j))
  have hs : (⋃ i ∈ s, F i) ⊆ toMeasurable μ V := by
    simp only [iUnion_subset_iff]
    intro i _
    rintro _ ⟨x,hx,rfl⟩
    exact hx.1.2
  have hu : ∑ i ∈ s, μ (F i) ≤ μ V := by
    rw [←measure_biUnion_finset hd (fun i _ => measurableSet_flow_image _ (hh i))]
    exact (measure_mono hs).trans_eq (measure_toMeasurable V)
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_mul hM.le,ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg),
    Finset.mul_sum]
  apply le_trans _ (hu.trans hV)
  apply Finset.sum_le_sum
  intro i hi
  rw [ofReal_measureReal (W.finite_sub ((hb i hi).trans (ha i)))]
  exact (mul_le_mul_right (measure_mono (hb i hi)) _).trans
    (μ_lower _ (hh i) ((ha i).trans W.sector) fun _ hx => hx.2)

end Bianchi32.Occ
