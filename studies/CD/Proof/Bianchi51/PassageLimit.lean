module
public import Bianchi51.PassageTravel

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Bianchi32.Flight Set Filter
open BianchiZero BianchiAttractor Bianchi32.Free Bianchi32.Flight.TrueFrame
open Bianchi32.Flight.Passage
open BianchiPast (Sector)
open scoped Topology

namespace Traversal

/-! Compactness at a prescribed intermediate normal velocity. The
vanishing inactive amplitudes are read off from the logarithmic walls
before passing to the limit. -/

variable {i : Wall} {d : ℕ → Data} {T L b : ℕ → ℝ} {Y P : W}
    {K : Set State} {q : ℕ → State} {z : State}

theorem conserved_limit {x y : ℕ → ℝ} {u v : ℝ} (i : Wall)
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v)) (h : -2 ≤ u) :
    Tendsto (fun n => conserved i (x n) (y n)) atTop (𝓝 (conserved i u v)) := by
  cases i
  · exact hx
  · exact hy
  · exact (hy.sub_const 2).div (hx.add_const 4) (by linarith : u+4 ≠ 0)

theorem normal_continuous (i : Wall) : Continuous (fun q : State => coord i (vel q)) := by
  cases i <;> simp only [coord,vel,ray] <;> fun_prop

theorem limit_wall (ht : Tendsto (fun n => tiny (L n)) atTop (𝓝 0))
    (hf : ∀ᶠ n in atTop, Sector (q n) ∧ Far i (L n) (q n))
    (hz : z ∈ space) (hlim : Tendsto q atTop (𝓝 z)) : WallState i z := by
  have hc := tendsto_pi_nhds.mp hlim
  have he := hf.mono fun _ h => passive_small h.1 h.2
  have zero (k : Fin 6) (h : ∀ᶠ n in atTop, q n k ^ 2 ≤ tiny (L n)) : z k = 0 := by
    have hh := le_of_tendsto_of_tendsto ((hc k).pow 2) ht h
    exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
  exact ⟨hz,ge_of_tendsto (hc 2) (hf.mono fun _ h => h.1.2.2.le),
    zero 5 (he.mono fun _ h => h.1),
    fun hi => zero 2 (he.mono fun _ h => h.2.1 hi),
    fun hi => zero 3 (he.mono fun _ h => h.2.2.1 hi),
    fun hi => zero 4 (he.mono fun _ h => h.2.2.2 hi)⟩

theorem limit_point (H : Scales T L) (hk : IsClosed K)
    (hq : ∀ n, Sector (q n))
    (hf : ∀ᶠ n in atTop, q n ∈ K ∧ Far i (L n) (q n))
    (hr : Regular P) (hr' : Regular (unitDir (reflect i P))) {r : ℝ}
    (hn : ∀ᶠ n in atTop, coord i (vel (q n)) =
      (1-r)*coord i P + r*coord i (unitDir (reflect i P)))
    (hc : Tendsto (fun n => conserved i (q n 0) (q n 1)) atTop
      (𝓝 (conserved i (X P) (Z P)))) :
    ∃ z ∈ K, WallState i z ∧
      z 0 = (1-r)*X P + r*X (unitDir (reflect i P)) ∧
      z 1 = (1-r)*Z P + r*Z (unitDir (reflect i P)) := by
  obtain ⟨z,hz,φ,hφ,hlim⟩ := space_compact.tendsto_subseq
    (x := q) (fun n => (hq n).1)
  have he := hφ.tendsto_atTop.eventually hf
  have hw : WallState i z := limit_wall (L := L ∘ φ)
    ((limit_tiny H).comp hφ.tendsto_atTop)
    (he.mono fun n h => ⟨hq (φ n),h.2⟩) hz hlim
  have hzK := hk.mem_of_tendsto hlim (he.mono fun _ h => h.1)
  refine ⟨z,hzK,hw,interpolate hr hr' hz ?_ ?_⟩
  · have hu := (normal_continuous i).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique_of_eventuallyEq hu tendsto_const_nhds
      (hφ.tendsto_atTop.eventually hn)
  · have hu := conserved_limit i (tendsto_pi_nhds.mp hlim 0)
      (tendsto_pi_nhds.mp hlim 1) (abs_le.mp (BianchiPast.coord _ hz 0)).1
    exact tendsto_nhds_unique hu (hc.comp hφ.tendsto_atTop)

theorem chord (H : Scales T L) (hk : IsClosed K)
    (ha : AtRay d T Y P) (hr : Regular P)
    (hr' : Regular (unitDir (reflect i P))) (hi : coord i P < 0)
    (hy : ∀ j : Wall, j ≠ i → 0 < coord j Y)
    (hb : Tendsto (fun n => b n / T n) atTop (𝓝 0))
    (hout : AtRay (fun n => advance (d n) (b n)) T Y (unitDir (reflect i P)))
    (hK : ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → orbit (d n).val t ∈ K) :
    Chord K i P := by
  intro r h
  have hh := crossings H ha hr hr' hi hy hb hout h
  obtain ⟨S,hS,hv⟩ := eventually_iff_exists_mem.mp hh
  classical
  let t (n : ℕ) := if h : n ∈ S then Classical.choose (hv n h) else 0
  let q (n : ℕ) := orbit (d n).val (t n)
  have he : ∀ᶠ n in atTop,
      (q n ∈ K ∧ Far i (L n) (q n)) ∧
      coord i (vel (q n)) = (1-r)*coord i P + r*coord i (unitDir (reflect i P)) ∧
      |conserved i (q n 0) (q n 1) -
        conserved i (orbit (d n).val 0 0) (orbit (d n).val 0 1)| ≤ err (L n)*|b n| := by
    filter_upwards [hS,hK] with n hn hk
    simp only [q,t,dite_eq_left hn]
    obtain ⟨ht,hn',hf,hc⟩ := Classical.choose_spec (hv n hn)
    exact ⟨⟨hk _ ht.1,hf⟩,hn',hc⟩
  refine limit_point H hk (q := q) (fun n => sector (d n) (t n))
    (he.mono fun _ h => h.1) hr hr' (he.mono fun _ h => h.2.1) ?_
  exact limit_diff (conserved_limit i ha.x ha.z (TrueCurve.x_lower hr))
    (budget H hb) (he.mono fun _ h => h.2.2)

end Traversal
end Bianchi51
