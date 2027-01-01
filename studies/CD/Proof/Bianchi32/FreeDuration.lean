module
public import Bianchi32.FreeStability

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Estimates allowing different stopping times for the two trajectories.
The flights only have to stay in the free region up to their own stops. -/

variable {d e : Data} {L D M t s : ℝ}

def rapid (L M : ℝ) : ℝ := 400*tiny L*(1+M)^3

theorem rapid_pos (L : ℝ) (hm : 0 ≤ M) : 0 < rapid L M := by
  have := tiny_pos L
  unfold rapid
  positivity

theorem rapid_mono (L : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) : rapid L s ≤ rapid L t := by
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · have := tiny_pos L; positivity

theorem loss_le (L : ℝ) (hm : 0 ≤ M) : loss L M ≤ rapid L M := by
  have h0 := loss_nonneg L M
  have h1 := mul_nonneg h0 hm
  unfold loss at h0 h1 ⊢
  unfold rapid
  linarith only [h0,h1]

theorem error_le (L : ℝ) (hm : 0 ≤ M) : error L M ≤ rapid L M := by
  refine le_trans ?_ (loss_le L hm)
  have := loss_nonneg L M
  unfold error loss at *
  linarith

theorem speed_le (L : ℝ) (hm : 0 ≤ M) :
    48*tiny L*M + 2*tiny L ≤ rapid L M := by
  refine le_trans ?_ (error_le L hm)
  unfold error
  have hp := tiny_pos L
  linarith only [hp,mul_nonneg hp.le hm,mul_nonneg hp.le (sq_nonneg M)]

theorem accel_le (L : ℝ) (hm : 0 ≤ M) : 48*tiny L ≤ rapid L M := by
  refine le_trans ?_ (error_le L hm)
  unfold error
  have hp := tiny_pos L
  linarith only [hp,mul_nonneg hp.le hm,mul_nonneg hp.le (sq_nonneg M)]

theorem scalar_lip {f f' : ℝ → ℝ} {c : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hs : 0 ≤ s) (hst : s ≤ t) (hb : ∀ u ∈ Icc 0 t, |f' u| ≤ c) :
    |f t - f s| ≤ c * |t-s| := by
  rcases hst.eq_or_lt with h|h
  · subst t; simp
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f f' h hc.continuousOn (fun u _ => hd u)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  rw [←he,abs_mul]
  exact mul_le_mul_of_nonneg_right (hb u ⟨hs.trans hu.1.le,hu.2.le⟩) (abs_nonneg _)

theorem duration (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M)
    (hf : Within d L t) : ErrClose d d t s (rapid L M * |t-s|) := by
  have hm := hs.trans (hst.trans ht)
  constructor
  · intro i
    refine scalar_lip (posErr_deriv i d) hs hst ?_
    intro u hu
    have hu' := speed_error hu.1 (hf.mono hu.2) i
    unfold dirErr
    rw [sub_add_eq_add_sub]
    exact hu'.trans ((speed_le L hu.1).trans (rapid_mono L hu.1 (hu.2.trans ht)))
  · intro i
    have h := scalar_lip (vel_deriv i d) hs hst (c := rapid L M)
      (fun u hu => (accel_bound (sector d u) (hf u hu) i).trans (accel_le L hm))
    simpa only [dirErr,sub_sub_sub_cancel_right] using h

theorem ErrClose.symm (h : ErrClose d e s t D) : ErrClose e d t s D :=
  ⟨fun i => (abs_sub_comm _ _).trans_le (h.pos i),
    fun i => (abs_sub_comm _ _).trans_le (h.dir i)⟩

theorem Close.symm {q p : State} (h : Close D q p) : Close D p q :=
  ⟨fun i => (abs_sub_comm _ _).trans_le (h.pos i),
    fun i => (abs_sub_comm _ _).trans_le (h.dir i)⟩

theorem ErrClose.trans {f : Data} {u K : ℝ} (h : ErrClose d e s t D)
    (g : ErrClose e f t u K) : ErrClose d f s u (D+K) :=
  ⟨fun i => (abs_sub_le _ _ _).trans (add_le_add (h.pos i) (g.pos i)),
    fun i => (abs_sub_le _ _ _).trans (add_le_add (h.dir i) (g.dir i))⟩

theorem stability_le (hL : 0 ≤ L) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M)
    (hr : rapid L M ≤ 1/2) (hu : Within d L t) (hv : Within e L s)
    (h0 : Close D (orbit d.val 0) (orbit e.val 0)) :
    ErrClose d e t s (rapid L M * (D + |t-s|)) := by
  have hm := rapid_mono L hs (hst.trans ht)
  have h := stability hL hs (((loss_le L hs).trans hm).trans hr) (hu.mono hst) hv h0
  rw [mul_add,add_comm]
  exact (duration hs hst ht hu).trans (h.mono (mul_le_mul_of_nonneg_right hm h0.nonneg))

theorem stability_stops (hL : 0 ≤ L) (hs : s ∈ Icc 0 M) (ht : t ∈ Icc 0 M)
    (hr : rapid L M ≤ 1/2) (hu : Within d L s) (hv : Within e L t)
    (h0 : Close D (orbit d.val 0) (orbit e.val 0)) :
    ErrClose d e s t (rapid L M * (D + |s-t|)) := by
  rcases le_total t s with h|h
  · exact stability_le hL ht.1 h hs.2 hr hu hv h0
  · rw [abs_sub_comm]
    exact (stability_le hL hs.1 h ht.2 hr hv hu h0.symm).symm

end Bianchi32.Free
