module
public import Nonlinear.LandRay
public import Nonlinear.LandTarget

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
  Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
  Nonlinear.Trap Set Filter
open scoped Topology

/-! Compactness turns the sequential statement for varying terminal
rays into one uniform entrance test. Only the two endpoint scores
need a sign, so no shooting parameter in the interior is selected in advance. -/

variable {l r : ℝ} {f : ℕ → Icc l r → Data} {T : ℕ → ℝ}

private theorem uniform_entry (ha : Icc l r ⊆ {p | Landable p})
    (hT : Tendsto T atTop atTop)
    (hf : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (x : ℕ → Icc l r) (y : Icc l r), Tendsto x atTop (𝓝 y) →
        ∃ Y : W, Inside Y ∧ Y.v < Y.u ∧ Y.v < Y.m ∧
          AtRay (fun n => f (k n) (x n)) (T ∘ k) Y (unitDir (hp y.val 0)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i, Ready δ (orbit (f n i).val 0) := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨k,hk,hbad⟩ := extraction_of_frequently_atTop he
  simp only [not_forall] at hbad
  choose x hx using hbad
  obtain ⟨y,g,hg,hy⟩ := CompactSpace.tendsto_subseq x
  have ht := hk.tendsto_atTop.comp hg.tendsto_atTop
  obtain ⟨Y,hY,hu,_,hr⟩ := hf (k ∘ g) ht (x ∘ g) y hy
  have hm := Landable.margin (ha y.property)
  obtain ⟨n,hn⟩ := (ray_entry (hT.comp ht) hr hY hu hm hδ).1.exists
  exact hx (g n) hn

/-- A fixed positive tube width works at every sufficiently large
index, including the two opposite score inequalities. -/
theorem land_ready (hl : l < target) (hr : target < r)
    (ha : Icc l r ⊆ {p | Landable p})
    (hT : Tendsto T atTop atTop)
    (hf : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (x : ℕ → Icc l r) (y : Icc l r), Tendsto x atTop (𝓝 y) →
        ∃ Y : W, Inside Y ∧ Y.v < Y.u ∧ Y.v < Y.m ∧
          AtRay (fun n => f (k n) (x n)) (T ∘ k) Y (unitDir (hp y.val 0))) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 5 ∧ ∀ᶠ n in atTop,
      (∀ i, Ready δ (orbit (f n i).val 0)) ∧
      δ ≤ score (orbit (f n ⟨l, le_rfl, (hl.trans hr).le⟩).val 0) ∧
      score (orbit (f n ⟨r, (hl.trans hr).le, le_rfl⟩).val 0) ≤ -δ := by
  let i : Icc l r := ⟨l, le_rfl, (hl.trans hr).le⟩
  let j : Icc l r := ⟨r, (hl.trans hr).le, le_rfl⟩
  let e (x : ℝ) := -5 * X (unitDir (hp x 0)) / 2 - 4
  have he (y : Icc l r) : Tendsto (fun n => score (orbit (f n y).val 0))
      atTop (𝓝 (e y.val)) := by
    obtain ⟨Y,hY,hu,_,hy⟩ := hf id tendsto_id (fun _ => y) y tendsto_const_nhds
    exact (ray_entry hT hy hY hu (Landable.margin (ha y.property)) zero_lt_one).2
  have hp : 0 < e l := Landable.positive (ha i.property) hl
  have hn : e r < 0 := Landable.negative (ha j.property) hr
  let δ := min (1 / 5) (min (e l / 2) (- e r / 2))
  have hd : 0 < δ := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  have hu : δ < e l := (min_le_of_right_le (min_le_left _ _)).trans_lt (by linarith)
  have hv : e r < -δ := by
    have := show δ ≤ -e r / 2 from min_le_of_right_le (min_le_right _ _)
    linarith
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [uniform_entry ha hT hf hd,(he i).eventually_const_lt hu,
    (he j).eventually_lt_const hv] with n hn hi hj
  exact ⟨hn,hi.le,hj.le⟩

/-- Connect the terminal angular family to the exact trapping argument. -/
theorem land {l r : ℝ} (hl : l < target) (hr : target < r)
    (ha : Icc l r ⊆ {p | Landable p}) {f : ℕ → Icc l r → Data}
    (hc : ∀ n, Continuous (f n)) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (hf : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (x : ℕ → Icc l r) (y : Icc l r), Tendsto x atTop (𝓝 y) →
        ∃ Y : W, Inside Y ∧ Y.v < Y.u ∧ Y.v < Y.m ∧
          AtRay (fun n => f (k n) (x n)) (T ∘ k) Y (unitDir (hp y.val 0)))
    (htrap : ∀ {d : Icc l r → Data} {δ : ℝ}, Continuous d → 0 < δ → δ ≤ 1 / 5 →
      (∀ i, Ready δ (orbit (d i).val 0)) → ∀ {i j : Icc l r},
      δ ≤ score (orbit (d i).val 0) → score (orbit (d j).val 0) ≤ -δ →
      ∃ k, Tendsto (orbit (d k).val) atTop (𝓝 sharp)) :
    ∃ n p, Tendsto (orbit (f n p).val) atTop (𝓝 sharp) := by
  obtain ⟨δ,hd,hsmall,he⟩ := land_ready hl hr ha hT hf
  obtain ⟨n,hready,hu,hv⟩ := he.exists
  exact ⟨n,htrap (hc n) hd hsmall hready hu hv⟩

end Nonlinear.Gate
