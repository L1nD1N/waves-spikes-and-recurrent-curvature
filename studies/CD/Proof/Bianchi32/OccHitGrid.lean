module
public import Bianchi32.OccHitBoxes
public import Bianchi32.OccSublevel

@[expose] public section
noncomputable section
namespace Bianchi32.Occ.Hit
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Flight
open scoped ENNReal Real

/-! Round up each entry to the next grid point. A bounded forward
translation preserves a lower bound for the accumulated clock, even
when several tests fail at the same entry. -/

variable {O : Set Data} (W : Window O)
variable {C L T t a K : ℝ} {d : Data} {x : Vec} {i : Wall} {Z : Finset ℝ}

/-- The longer grid extends past the last possible contact of a block. -/
def horizon (T : ℝ) := Finset.range (⌈2*T/(3*W.C)⌉₊ + 1)

theorem round_up (ht : t ∈ Icc T (3*T)) :
    ∃ k ∈ horizon W T, t ≤ grid W T k ∧ grid W T k ≤ t + 3*W.C := by
  let k := ⌈(t-T)/(3*W.C)⌉₊
  have hc := W.Cpos
  have hp : 0 < 3*W.C := by positivity
  have hk : k ∈ horizon W T :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.ceil_mono
      (div_le_div_of_nonneg_right (by linarith [ht.2]) hp.le)))
  have h₁ := (div_le_iff₀ hp).mp (Nat.le_ceil ((t-T)/(3*W.C)))
  have h₂ : (k : ℝ) < (t-T)/(3*W.C)+1 :=
    Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ht.1) hp.le)
  have h₃ := (lt_div_iff₀ hp).mp (show (k:ℝ)-1 < (t-T)/(3*W.C) by linarith)
  refine ⟨k,hk,?_,?_⟩ <;> unfold grid <;> linarith

theorem upper_total (ht : 0 ≤ t) (ht' : t ≤ 4*T)
    (hT : 3*W.C ≤ T) (hx : x ∈ W.D) :
    total (orbit x t) ≤ 32*T := by
  linarith only [(clock_bounds (W.sector hx) ht).2,W.bound x hx,W.Cpos,hT,ht']

private theorem log_ranges {q : State} (h : Sector q) (ht : total q ≤ 32*T) :
    ∀ j, coord j (walls q) ∈ Icc 0 (32*T) := by
  obtain ⟨hm,h₁,hu,h₂,_⟩ := log_bounds h ht
  have hv := (walls_nonneg h.1 h.2.2 h.2.1).2.2
  intro j
  cases j
  · exact ⟨hm,h₁⟩
  · exact ⟨hu,h₂⟩
  · refine ⟨hv,?_⟩
    change vv q ≤ 32*T
    unfold vv
    unfold total at ht
    linarith

/-- At the hit, test just the active normal, the two special first
components, and separation from the other walls. -/
def fails (a T : ℝ) (i : Wall) (q : State) : Prop :=
  (∃ j, j ≠ i ∧ coord j (walls q) ≤ a*T) ∨
    |coord i (Free.vel q)| ≤ a ∨ |q 0| ≤ a ∨ |q 0 + 8/5| ≤ a

private theorem close_logs (ht : 0 ≤ t) (ht' : t ≤ 3*C)
    (hL : 72*C ≤ L) (hl : Free.Above L (walls (orbit d.val 0))) :
    Free.Within d (L/2) t ∧
    ∀ i, |coord i (walls (orbit d.val t)) - coord i (walls (orbit d.val 0))| ≤ 36*C := by
  have h (s : ℝ) (hs : s ∈ Icc 0 t) (i : Wall) :
      |coord i (walls (orbit d.val s)) - coord i (walls (orbit d.val 0))| ≤ 36*C := by
    have hu := wall_change d i s
    rw [abs_of_nonneg hs.1] at hu
    exact hu.trans (by linarith [hs.2])
  refine ⟨?_,h t ⟨ht,le_rfl⟩⟩
  intro s hs i
  linarith only [hL,(abs_le.mp (h s hs i)).1,hl i]

/-- Geometric cover in unscaled coordinates. -/
private theorem land_target (ht : 0 ≤ t) (ht' : t ≤ 3*C) (hc : 1 ≤ C)
    (hL : 72*C ≤ L) (hA : 36*C ≤ a*T) (ha : Real.exp (-L) ≤ a)
    (hl : Free.Above L (walls (orbit d.val 0)))
    (he : coord i (walls (orbit d.val 0)) = L)
    (hb : fails a T i (orbit d.val 0)) (hg : total (orbit d.val t) ≤ 32*T)
    (hK : 0 < K)
    (hnet : ∀ p : ℝ, |p| ≤ π → ∀ i : Check, ∃ c ∈ Z, |p-c| ≤ K * |i.value p|) :
    let q := orbit d.val t
    1 ≤ vv q ∧ (![mm q,uu q,vv q,arg q] : Vec) ∈ target T L C a (165*K) Z := by
  let q := orbit d.val t
  let y : Vec := ![mm q,uu q,vv q,arg q]
  obtain ⟨hf,hh⟩ := close_logs ht ht' hL hl
  have h₁ : 1 ≤ vv q := by
    have hv : L/2 ≤ vv q := hf t ⟨ht,le_rfl⟩ .curvature
    linarith
  have hs : slab T L C i y := by
    refine ⟨log_ranges (Free.sector d t) hg,?_⟩
    rw [←he]
    exact hh i
  refine ⟨h₁,mem_iUnion₂.mpr ⟨i,mem_sides i,?_⟩⟩
  rcases hb with ⟨j,hj,hj'⟩|hb
  · left
    refine mem_iUnion₂.mpr ⟨j,mem_sides j,hs,hj,?_,arg_bound q⟩
    change coord j (walls (orbit d.val t)) ≤ 2*a*T
    linarith only [(abs_le.mp (hh j)).2,hj',hA]
  · right
    have htiny : Free.tiny (L/2) ≤ a := by
      rwa [Free.tiny,show -2*(L/2) = -L by ring]
    have htest : ∃ f : Check, |f.eval (orbit d.val 0)| ≤ a := by
      rcases hb with h|h|h
      · exact ⟨.speed i,h⟩
      · exact ⟨.first,h⟩
      · exact ⟨.regular,h⟩
    obtain ⟨f,hf'⟩ := htest
    obtain ⟨p,hp,hp'⟩ := hnet _ (arg_bound q) f
    refine mem_iUnion₂.mpr ⟨p,hp,hs,?_⟩
    exact hp'.trans ((mul_le_mul_of_nonneg_left (test_nearby ht ht' hc hf htiny hf')
      hK.le).trans_eq (by ring))

theorem grid_entry (hT : 3*W.C ≤ T) (hL : 72*W.C ≤ L)
    (hA : 36*W.C ≤ a*T) (ha : Real.exp (-L) ≤ a)
    (hx : x ∈ W.D) (ht : t ∈ Icc T (3*T))
    (hl : Free.Above L (walls (orbit x t)))
    (he : coord i (walls (orbit x t)) = L)
    (hb : fails a T i (orbit x t))
    (hK : 0 < K)
    (hnet : ∀ p : ℝ, |p| ≤ π → ∀ i : Check, ∃ c ∈ Z, |p-c| ≤ K * |i.value p|) :
    ∃ k ∈ horizon W T, t ≤ grid W T k ∧
      flow (grid W T k) x ∈ gridSet T L W.C a (165*K) Z := by
  obtain ⟨k,hk,h₁,h₂⟩ := round_up W ht
  let e : Data := ⟨x,W.sector hx⟩
  let d := advance e t
  have hd (s : ℝ) : orbit d.val s = orbit x (t+s) := run_advance e t s
  have hd₀ : orbit d.val 0 = orbit x t := by rw [hd,add_zero]
  let r := grid W T k - t
  have hdr : orbit d.val r = orbit x (grid W T k) := by rw [hd,show t+r = grid W T k by unfold r; ring]
  have hr : r ≤ 3*W.C := by unfold r; linarith
  have hg : total (orbit d.val r) ≤ 32*T := by
    rw [hdr]
    exact upper_total W (by linarith [W.Cpos,ht.1]) (by linarith [ht.2]) hT hx
  rw [←hd₀] at hl he hb
  obtain ⟨hv,hy⟩ := land_target (sub_nonneg.mpr h₁) hr W.big hL hA ha hl he hb hg hK hnet
  rw [hdr] at hv hy
  refine ⟨k,hk,h₁,⟨flow_positive _ (W.sector hx),by rwa [stateOf_flow]⟩,?_⟩
  change LogVol.signedScaled 1 (flow (grid W T k) x) ∈ target T L W.C a (165*K) Z
  simpa only [LogVol.signedScaled,stateOf_flow,div_one,arg] using hy

end Bianchi32.Occ.Hit
