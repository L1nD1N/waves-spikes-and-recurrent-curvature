module
public import Bianchi32.OccPick
public import Bianchi32.OccHit
public import Bianchi32.Selection

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real


open Transport

/-! A deterministic choice of one observation time per block. The
deletions include every bad contact, even between observation times.
The same initial point survives all these tests at once. -/

variable {O : Set Data} (W : Window O)

structure Inspect (x : Vec) (T z L s : ℝ) (U : Set Vec) : Prop where
  range : s ∈ Icc T (11/10*T)
  upper : total (orbit x s) ≤ 8*T
  support : z^2*T ≤ 1 + I (orbit x s)
  interior : Free.Above (z^5*T) (walls (orbit x s))
  outside : LogVol.signedScaled T (flow s x) ∉ U
  clear : x ∉ badHits W T z L

structure Level (T z L : ℝ) : Prop where
  high : 3*W.C ≤ T
  pos : 0 < z
  small : z ≤ 1/16
  floor : 72*W.C ≤ L
  width : 36*W.C ≤ z^6*T
  decay : Real.exp (-L) ≤ z^6

variable {W} {T z L : ℝ}

theorem Level.tpos (h : Level W T z L) : 0 < T := by linarith [h.high,W.big]
theorem Level.unit (h : Level W T z L) : z ≤ 1 := by linarith [h.small]
theorem Level.deeper (h : Level W T z L) : z^6*T ≤ z^5*T :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.pos.le h.unit (by decide)) h.tpos.le
theorem Level.mid (h : Level W T z L) : 1 ≤ z^5*T :=
  le_trans (by linarith [W.big]) (h.width.trans h.deeper)

variable (W)

def Budget (B : ℝ) : Prop :=
  ∀ T z L : ℝ, Level W T z L →
    ∀ U : Set Vec, volume U ≤ ENNReal.ofReal (allowance W z) →
    ∃ (s : ℝ) (b : Set Vec), b ⊆ W.D ∧ μ.real b ≤ B*z ∧
      ∀ x ∈ W.D, x ∉ b → Inspect W x T z L s U

theorem has_budget : ∃ B, 0 < B ∧ Budget W B := by
  obtain ⟨B,hB,h⟩ := pick_time W
  obtain ⟨C,hC,h'⟩ := badHits_bound W
  refine ⟨B+C,by positivity,?_⟩
  intro T z L g U hv
  obtain ⟨s,b,hs,hb,hm,hh⟩ := h T z (by linarith [W.big,g.high]) g.pos g.unit g.mid U hv
  refine ⟨s,b ∪ badHits W T z L,union_subset hb (fun _ hx => hx.1),?_,?_⟩
  · rw [add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add hm
      (h' T z L g.high g.pos g.unit g.floor g.width g.decay))
  · intro x hx hn
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hh _ hx (fun hu => hn (Or.inl hu))
    exact ⟨hs,h₁,h₂,h₃,h₄,fun hu => hn (Or.inr hu)⟩

def taperAt (a r : ℝ) (K i : ℕ) := a*r^min i (K-i)

theorem taperAt_zero (a r : ℝ) (K : ℕ) : taperAt a r K 0 = a := by
  simp [taperAt]
theorem taperAt_last (a r : ℝ) (K : ℕ) : taperAt a r K K = a := by
  simp [taperAt]

variable {r a B : ℝ} {K : ℕ}

theorem survivor (hB : 0 < B) (ha : 0 < a) (hr : 0 ≤ r) (hr' : r < 1)
    (hb : 2*(B*a)/(1-r) < μ.real W.D)
    (b : ℕ → Set Vec) (hs : ∀ i ≤ K, b i ⊆ W.D)
    (hm : ∀ i ≤ K, μ.real (b i) ≤ B*taperAt a r K i) :
    ∃ x ∈ W.D, ∀ i ≤ K, x ∉ b i := by
  let V := ⋃ i ∈ Finset.range (K+1), b i
  have hv : V ⊆ W.D := iUnion₂_subset fun i hi =>
    hs i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hh : μ.real V < μ.real W.D := by
    refine lt_of_le_of_lt ((measureReal_biUnion_finset_le _ _).trans
      ((Finset.sum_le_sum ?_).trans (taper hr hr' (mul_pos hB ha).le K))) hb
    intro i hi
    rw [mul_assoc]
    exact hm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hn : ¬W.D ⊆ V := fun h => hh.ne (congrArg μ.real (Subset.antisymm hv h))
  obtain ⟨x,hx,h⟩ := not_subset.mp hn
  exact ⟨x,hx,fun i hi hi' =>
    h (mem_iUnion₂_of_mem (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)) hi')⟩

end Bianchi32.Occ

