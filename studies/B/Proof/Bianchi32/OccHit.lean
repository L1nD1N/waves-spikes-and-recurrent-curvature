module
public import Bianchi32.OccHitGrid

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Flight
open scoped ENNReal Real

/-! A union bound over all possible bad *actual* entries in one block.
No hypothesis about the number or order of encounters is used. The
rounded images are disjoint because they lie in distinct grid translates
of the compact sampling window. -/

variable {O : Set Data} (W : Window O)

def badHits (T z L : ℝ) : Set Vec :=
  {x | x ∈ W.D ∧ ∃ s ∈ Icc T (11/10*T), z^2*T ≤ 1 + I (orbit x s) ∧
    ∃ t ∈ Icc s (3*T), Free.Above L (walls (orbit x t)) ∧
      ∃ i : Wall, coord i (walls (orbit x t)) = L ∧ Hit.fails (z^6) T i (orbit x t)}

theorem badHits_subset (T z L : ℝ) : badHits W T z L ⊆ W.D := fun _ h => h.1

theorem badHits_bound_sq :
    ∃ B : ℝ, 0 < B ∧ ∀ T z L : ℝ, 3*W.C ≤ T → 0 < z →
      72*W.C ≤ L → 36*W.C ≤ z^6*T → Real.exp (-L) ≤ z^6 →
      μ.real (badHits W T z L) ≤ B*z^2 := by
  obtain ⟨Z,K,hK,hnet⟩ := Hit.finite_net
  let B := 4*√3*Hit.coeff W.C (165*K) Z
  have hc := W.Cpos
  have hb : 0 < B := mul_pos (by positivity) (Hit.coeff_pos hc (by positivity) Z)
  refine ⟨B*W.C^2,by positivity,?_⟩
  intro T z L hT hz hL hA ha
  have ht : 0 < T := by linarith
  let V := Hit.gridSet T L W.C (z^6) (165*K) Z
  let M := (z^2*T/W.C)^2
  let b (i : ℕ) := {x | x ∈ W.D ∧ flow (grid W T i) x ∈ V ∧
    M ≤ Real.exp (2*Sclock x (grid W T i))}
  have hM : 0 < M := by unfold M; positivity
  have hV : μ V ≤ ENNReal.ofReal (B*z^6*T^2) :=
    Hit.grid_volume ht hc (by positivity) (by positivity) L Z
  have hsubset : badHits W T z L ⊆ ⋃ i ∈ Hit.horizon W T, b i := by
    rintro x ⟨hx,s,hs,hj,t,ht',hl,i,he,hf⟩
    obtain ⟨k,hk,hg,hv⟩ := Hit.grid_entry W hT hL hA ha hx
      ⟨hs.1.trans ht'.1,ht'.2⟩ hl he hf hK hnet
    refine mem_iUnion₂.mpr ⟨k,hk,hx,hv,jac_level W (by positivity) ?_⟩
    exact (hj.trans (W.supp x hx s (ht.le.trans hs.1))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mono_S x (ht'.1.trans hg))) hc.le)
  have hbound := grid_bound W (T := T) (s := Hit.horizon W T) (b := b)
    hM (by positivity) hV (fun _ _ _ h => h)
  have hfinite : μ (⋃ i ∈ Hit.horizon W T, b i) ≠ ∞ :=
    W.finite_sub (iUnion₂_subset fun _ _ _ h => h.1)
  apply (measureReal_mono hsubset hfinite).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_of_mul_le_mul_left _ hM
  apply hbound.trans_eq
  unfold M
  field_simp

theorem badHits_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ T z L : ℝ, 3*W.C ≤ T → 0 < z → z ≤ 1 →
      72*W.C ≤ L → 36*W.C ≤ z^6*T → Real.exp (-L) ≤ z^6 →
      μ.real (badHits W T z L) ≤ B*z := by
  obtain ⟨B,hB,hh⟩ := badHits_bound_sq W
  exact ⟨B,hB,fun T z L ht hz hz' hl hA ha =>
    (hh T z L ht hz hl hA ha).trans
      (mul_le_mul_of_nonneg_left (by nlinarith) hB.le)⟩

variable {T z s t : ℝ} {d : Data} {p : Free.Scale}

/-- Transfer the complement of the bad event to the exact input needed
by the free-flight decomposition. The time t is relative to the selected
start s and the terminal point must lie in the same sampling block. -/
theorem tested_of_not_badHits (hd : d.val ∈ W.D)
    (hs : s ∈ Icc T (11/10*T)) (hj : z^2*T ≤ 1 + I (orbit d.val s))
    (ht : s+t ≤ 3*T) (hA : p.A ≤ z^6*T) (ha : p.a ≤ z^6)
    (hbad : d.val ∉ badHits W T z p.L) :
    Free.Tested p (advance d s) t := by
  intro u hu hi i he
  rw [run_advance] at hi he ⊢
  have hb : ¬Hit.fails (z^6) T i (orbit d.val (s+u)) := fun h =>
    hbad ⟨hd,s,hs,hj,s+u,⟨by linarith [hu.1],by linarith [hu.2]⟩,hi,i,he,h⟩
  unfold Hit.fails at hb
  push Not at hb
  exact ⟨fun j hj => hA.trans (hb.1 j hj).le,
    ha.trans hb.2.1.le,ha.trans hb.2.2.1.le,ha.trans hb.2.2.2.le⟩

theorem sample_of_not_badHits (hd : d.val ∈ W.D)
    (hs : s ∈ Icc T (11/10*T)) (hj : z^2*T ≤ 1 + I (orbit d.val s))
    (ht : t ∈ Icc (2*T) (11/10*(2*T))) (hT : 0 < T) (hzp : 0 < z) (hz : z ≤ 1)
    (hA : p.A ≤ z^6*T) (ha : p.a ≤ z^6) (hH : 2*T ≤ p.H)
    (hstart : Free.Above p.A (walls (orbit d.val s)))
    (hstop : Free.Above p.A (walls (orbit d.val t)))
    (hbad : d.val ∉ badHits W T z p.L) :
    Free.Sample p (advance d s) (t-s) := by
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_one₀ hzp.le hz (n := 6)) hT.le
  refine ⟨by linarith [hs.2,ht.1],by linarith [ht.2,hs.1],?_,?_,
    tested_of_not_badHits W hd hs hj (by linarith [ht.2]) hA ha hbad⟩
  · rwa [run_advance,add_zero]
  · rwa [run_advance,add_sub_cancel]

end Bianchi32.Occ
