module
public import Bianchi32.OccTaper
public import Bianchi32.FreeScatter

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real


open Transport

/-! Select one compact set of terminal directions before the number of
blocks is fixed. Exact central orbits are then available for all finite
lengths, with all the margins needed for the differential argument. -/

variable {O : Set Data} {W : Window O} {r a : ℝ} {K : ℕ}

theorem taper_adjacent (ha : 0 ≤ a) (hr : 1/2 ≤ r) (hr' : r ≤ 1) (K i : ℕ) :
    taperAt a r K i / 2 ≤ taperAt a r K (i+1) := by
  have h : 0 ≤ r := by linarith
  have hs : min (i+1) (K-(i+1)) ≤ min i (K-i)+1 := by omega
  unfold taperAt
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h hr' hs) ha
  rw [pow_succ] at he
  linarith only [he,mul_le_mul_of_nonneg_left hr (show 0 ≤ a*r^min i (K-i) by positivity)]

theorem taper_link {T z z' : ℝ} (ht : 0 < T) (hz : 0 < z)
    (hu : z ≤ 1/16) (h : z/2 ≤ z') : z^6*T ≤ z'^5*(2*T) := by
  have hp := mul_le_mul_of_nonneg_right hu (show 0 ≤ z^5*T by positivity)
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) h 5) (show 0 ≤ 2*T by positivity)
  linarith only [he,hp]

structure Track (W : Window O) (T z : ℕ → ℝ) (p : ℕ → Free.Scale) (K : ℕ)
    (c : Center) where
  d : Data
  time : ℕ → ℝ
  seed : d.val ∈ W.D
  range : ∀ i ≤ K, time i ∈ Icc (T i) (11/10*T i)
  upper : ∀ i ≤ K, total (orbit d.val (time i)) ≤ 8*T i
  interior : ∀ i ≤ K, Free.Above ((z i)^5*T i) (walls (orbit d.val (time i)))
  passes : ∀ i < K, Free.Sample (p i) (advance d (time i)) (time (i+1)-time i)
  terminal : RayAt (advance d (time K)) (T K) (c 0) (c 1) (c 2) (c 3)

structure Schedule (W : Window O) (T z : ℕ → ℝ) (p : ℕ → Free.Scale) : Prop where
  level : ∀ i, Level W (T i) (z i) (p i).L
  twice : ∀ i, T (i+1) = 2*T i
  width : ∀ i, (p i).A ≤ (z i)^6*T i
  angle : ∀ i, (p i).a ≤ (z i)^6
  length : ∀ i, 2*T i ≤ (p i).H

structure Selection (W : Window O) (r a : ℝ) (C : Set Center) : Prop where
  choose : ∀ (T : ℕ → ℝ) (p : ℕ → Free.Scale) (K : ℕ),
    Schedule W T (taperAt a r K) p →
    ∃ c ∈ C, Nonempty (Track W T (taperAt a r K) p K c)

theorem select {E : Set ℝ} (W : Window O) (hE : E.Countable)
    (hr : 1/2 ≤ r) (hr' : r < 1) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a < a₀ →
    ∃ C : Set Center, IsCompact C ∧ (∀ c ∈ C, Good E c) ∧ Selection W r a C := by
  classical
  obtain ⟨B,hB,h⟩ := has_budget W
  have hm : 0 < μ.real W.D := ENNReal.toReal_pos W.pos.ne' W.finite.ne
  have hrs : 0 < 1-r := sub_pos.mpr hr'
  refine ⟨μ.real W.D*(1-r)/(2*B),by positivity,?_⟩
  intro a ha hu
  have hb : 2*(B*a)/(1-r) < μ.real W.D := by
    rw [div_lt_iff₀ hrs]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 2*B)).mp hu]
  obtain ⟨U,C,_,hv,hc,hg,H⟩ := terminal_centers hE (show 0 < a^5 by positivity)
    (ENNReal.ofReal_pos.mpr (allowance_pos W ha))
  refine ⟨C,hc,hg,⟨?_⟩⟩
  intro T p K g
  let z := taperAt a r K
  let V (i : ℕ) := if i=K then U else ∅
  have hV (i : ℕ) : volume (V i) ≤ ENNReal.ofReal (allowance W (z i)) := by
    unfold V z
    split
    · subst i; rw [taperAt_last]; exact hv.le
    · simp
  choose s b hs hb' hi using fun i => h _ _ _ (g.level i) _ (hV i)
  obtain ⟨x,hx,hs'⟩ := survivor W (K := K) hB ha (by linarith) hr' hb b
    (fun i _ => hs i) (fun i _ => hb' i)
  let d : Data := ⟨x,W.sector hx⟩
  have hh (i : ℕ) (h : i ≤ K) : Inspect W d.val (T i) (z i) (p i).L (s i) (V i) :=
    hi i x hx (hs' i h)
  have he (i : ℕ) : stateOf (advance d (s i)).val = orbit d.val (s i) := by
    rw [←orbit_zero,run_advance,add_zero]
  have hl := hh K le_rfl
  have ht := (g.level K).mid
  have h₁ := hl.interior
  have h₂ := hl.outside
  simp only [V,ite_true,z,taperAt_last] at ht h₁ h₂
  obtain ⟨c,hc,_,hy⟩ := H (T K) (advance d (s K)) ht
    (by rw [he]; exact hl.upper) (by rw [he]; exact h₁) h₂
  refine ⟨c,hc,⟨d,s,hx,fun i h => (hh i h).range,fun i h => (hh i h).upper,
    fun i h => (hh i h).interior,?_,hy⟩⟩
  intro i hik
  have h₀ := hh i hik.le
  have h₁ := hh (i+1) hik
  have ht := g.level i
  refine sample_of_not_badHits W (d := d) hx h₀.range h₀.support
    (by rw [←g.twice]; exact h₁.range) ht.tpos ht.pos ht.unit
    (g.width _) (g.angle _) (g.length _) ?_ ?_ h₀.clear
  · exact fun j => (g.width i).trans (ht.deeper.trans (h₀.interior j))
  · have hb := taper_link ht.tpos ht.pos ht.small (taper_adjacent ha.le hr hr'.le K i)
    rw [←g.twice] at hb
    exact fun j => (g.width i).trans (hb.trans (h₁.interior j))

end Bianchi32.Occ

