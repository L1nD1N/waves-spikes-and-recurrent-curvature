module
public import Transition.PhysicalGainReadout
public import Transition.Clock
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.PhysicalGain
open Set Filter Tilt Gain
open scoped Topology Real

/-! ## Gain for real background coefficients

Fix the matched radius exp(−t), κ = exp(−L), and measure the negative
imaginary part of the intrinsic derivative at t = 0. The comparison
is in the four-component quotient. The assumptions concern only
the background coefficients and the initial data.
-/

def crest (A : ℝ → Base ℝ) (L : ℝ) (x : E) : ℝ :=
  -(Readout.reduced (A 0).toComplex (freq (kappa L)) x.ofLp).im

variable {L ε : ℕ → ℝ} {A : ℕ → ℝ → Base ℝ} {u : ℕ → ℝ → E}

private theorem speed {a : Base ℝ} {t d : ℝ} (h : Near a t d) (hs : d ≤ 1/2)
    (ht : t ≤ 0) : a.c ≠ 0 := by
  linarith only [speed_bound h hs ht]

theorem scaled_gain
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hs : ∀ n, ε n ≤ 1/2)
    (hd : Tendsto (fun n => ε n * Real.exp (6 * L n)) atTop (𝓝 0))
    (hA : ∀ n, ∀ t ∈ Icc (-L n) 0, Near (A n t) t (ε n))
    (hu : ∀ n, SolvesOn (generator (A n) (L n)) (u n) (-L n) 0)
    (hx : Tendsto (fun n => ‖u n (-L n) - incoming (L n)‖ * Real.exp (5 * L n))
      atTop (𝓝 0)) :
    Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (u n 0)) atTop (𝓝 (111/50)) ∧
    Tendsto (fun n => crest (A n) (L n) (u n 0)) atTop atTop := by
  obtain ⟨B,hB,hblock⟩ := block_bound
  obtain ⟨D,r,hD,hr,hsample⟩ := sample_bound
  have ha (n) := hA n 0 (right_mem_Icc.mpr (neg_nonpos.mpr (hL n)))
  have hp (n) : 0 ≤ ε n := (ha n).nonneg
  have hk (n) : 0 < kappa (L n) := Real.exp_pos _
  have hk1 (n) : kappa (L n) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL n))
  have hk0 : Tendsto (fun n => kappa (L n)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hl
  have hη : Tendsto (fun n => ε n / kappa (L n) * Real.exp (5 * L n)) atTop (𝓝 0) := by
    apply hd.congr
    intro n
    rw [kappa, Real.exp_neg, div_inv_eq_mul, mul_assoc, ← Real.exp_add]
    ring_nf
  have hηp (n) : 0 ≤ ε n / kappa (L n) := div_nonneg (hp n) (hk n).le
  have hη0 : Tendsto (fun n => ε n / kappa (L n)) atTop (𝓝 0) := by
    refine squeeze_zero hηp (fun n => le_mul_of_one_le_right (hηp n) ?_) hη
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (hL n))
  let δ := fun n => (B+D) * (ε n / kappa (L n)) + ‖u n (-L n) - incoming (L n)‖
  have hδ (n) : 0 ≤ δ n := add_nonneg
    (mul_nonneg (add_pos hB hD).le (hηp n)) (norm_nonneg _)
  have he : Tendsto (fun n => δ n * Real.exp (5 * L n)) atTop (𝓝 0) := by
    simpa only [δ, add_mul, mul_assoc, mul_zero, add_zero] using (hη.const_mul (B+D)).add hx
  have he0 : Tendsto δ atTop (𝓝 0) := by
    refine squeeze_zero hδ (fun n => le_mul_of_one_le_right (hδ n) ?_) he
    exact Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (hL n))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((he0.eventually (gt_mem_nhds zero_lt_one)).and
      ((hk0.eventually (gt_mem_nhds hr)).and (hη0.eventually (gt_mem_nhds hr))))
  have hN' (n : ℕ) := hN (n+N) (Nat.le_add_left _ _)
  have hδB (n) : B * (ε n / kappa (L n)) ≤ δ n := by
    unfold δ
    linarith only [mul_nonneg hD.le (hηp n), norm_nonneg (u n (-L n) - incoming (L n))]
  have hδD (n) : D * (ε n / kappa (L n)) ≤ δ n := by
    unfold δ
    linarith only [mul_nonneg hB.le (hηp n), norm_nonneg (u n (-L n) - incoming (L n))]
  have hδx (n) : ‖u n (-L n) - incoming (L n)‖ ≤ δ n :=
    le_add_of_nonneg_left (mul_nonneg (add_pos hB hD).le (hηp n))
  have hsub (n) (t) (ht : t ∈ Ico (-L n) 0) :
      ‖block (A n t) t (kappa (L n)) - lower t‖ ≤ δ n := by
    have H := hA n t (Ico_subset_Icc_self ht)
    exact (hblock H (hs n) (speed_bound H (hs n) ht.2.le) (hk n) (hk1 n)).trans (hδB n)
  have hR (n) (hn : N ≤ n) : ‖sample (A n 0) (kappa (L n)) - probe (kappa (L n))‖ ≤ δ n :=
    (hsample (ha n) (hs n) (hk n) (hk1 n) (hN n hn).2.1 (hN n hn).2.2).trans (hδD n)
  have hobs (n) : crest (A n) (L n) = sample (A n 0) (kappa (L n)) := funext fun x =>
    (sample_eq _ (hk n).ne' (speed (ha n) (hs n) le_rfl) x).symm
  simp only [hobs]
  rw [← tendsto_add_atTop_iff_nat N, ← tendsto_add_atTop_iff_nat N
    (f := fun n => sample (A n 0) (kappa (L n)) (u n 0))]
  exact Gain.scaled_gain (L := fun n => L (n+N)) (δ := fun n => δ (n+N))
    (R := fun n => sample (A (n+N) 0) (kappa (L (n+N)))) (u := fun n => u (n+N))
    (A := fun n t => block (A (n+N) t) t (kappa (L (n+N))))
    (hl.comp (tendsto_add_atTop_nat N)) (fun n => hL (n+N))
    (fun n => ⟨hδ _, (hN' n).1.le⟩) (he.comp (tendsto_add_atTop_nat N))
    (fun n => hsub (n+N)) (fun n => hR _ (Nat.le_add_left _ _))
    (fun n => hu (n+N)) (fun n => hδx (n+N))

theorem exists_gain_input {x : ℕ → E}
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hs : ∀ n, ε n ≤ 1/2)
    (hd : Tendsto (fun n => ε n * Real.exp (6 * L n)) atTop (𝓝 0))
    (hr : ∀ n, Regular (A n) (Icc (-L n) 0))
    (hA : ∀ n, ∀ t ∈ Icc (-L n) 0, Near (A n t) t (ε n))
    (hx : Tendsto (fun n => ‖x n - incoming (L n)‖ * Real.exp (5 * L n)) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ → Op, (∀ n, IsTransfer (generator (A n) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (U n 0 (x n))) atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n) (U n 0 (x n))) atTop atTop := by
  have hc (n) : ContinuousOn (generator (A n) (L n)) (Icc (-L n) 0) := by
    apply system_continuous
    apply block_continuous (hr n) _ _ (Real.exp_pos _).ne'
    · intro t ht
      linarith only [tilt_regular (hA n t ht) (hs n)]
    · intro t ht
      exact speed (hA n t ht) (hs n) ht.2
  choose U hU using fun n => exists_transfer (neg_nonpos.mpr (hL n)) (hc n)
  refine ⟨U, hU, scaled_gain (u := fun n t => U n t (x n)) hl hL hs hd hA
    (fun n => (hU n).solves (x n)) ?_⟩
  apply hx.congr
  intro n
  rw [(hU n).initial, ContinuousLinearMap.id_apply]

/-- At the incoming interface z = 1 use exactly the four f-components
of the constrained Taub mode. The crest readout is the physical one
computed on the actual background. -/
theorem exists_gain
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hs : ∀ n, ε n ≤ 1/2)
    (hd : Tendsto (fun n => ε n * Real.exp (6 * L n)) atTop (𝓝 0))
    (hr : ∀ n, Regular (A n) (Icc (-L n) 0))
    (hA : ∀ n, ∀ t ∈ Icc (-L n) 0, Near (A n t) t (ε n)) :
    ∃ U : ℕ → ℝ → Op, (∀ n, IsTransfer (generator (A n) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (U n 0 (incoming (L n))))
        atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n) (U n 0 (incoming (L n)))) atTop atTop :=
  exists_gain_input (x := fun n => incoming (L n)) hl hL hs hd hr hA (by simp)


/-! ## From the original background time

The reference radius and physical radius agree at u=0. The input
belongs to the slice R(u)=exp(L), identified by the inverse clock.
-/

theorem regular_matched {L d M : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ}
    (h : Clock.Close M (3/2) L d a R)
    (hu : ContinuousOn (fun u => (a u).U) (Clock.window L))
    (hc : ContinuousOn (fun u => (a u).c) (Clock.window L))
    (he : ContinuousOn (fun u => (a u).e) (Clock.window L))
    (hn : ContinuousOn (fun u => (a u).N) (Clock.window L)) :
    Regular (Clock.matched L a R) (Icc (-L) 0) := by
  have hv (u) (hu : u ∈ Clock.window L) : (a u).c ≠ 0 := by
    intro hz
    have hh := h.speed u hu
    rw [hz, zero_mul, zero_sub, abs_neg, abs_one] at hh
    linarith only [hh, h.small_error]
  have hh : ContinuousOn (fun u => (a u).h) (Clock.window L) := by
    refine (he.div hc hv).congr ?_
    intro u hu
    exact (mul_div_cancel_right₀ _ (hv u hu)).symm
  have hi : Icc (-L) 0 ⊆ Icc (-L) L := Icc_subset_Icc_right h.length
  have ho : ContinuousOn (Clock.inverse L R) (Icc (-L) 0) :=
    fun _ ht => (h.inverse_cont (hi ht)).continuousWithinAt
  have hm : MapsTo (Clock.inverse L R) (Icc (-L) 0) (Clock.window L) :=
    fun _ ht => Ioo_subset_Icc_self (h.inverse_mem (hi ht))
  exact ⟨hu.comp ho hm, hc.comp ho hm, hh.comp ho hm, hn.comp ho hm⟩

theorem matched_zero {L d : ℝ} {a : ℝ → Base ℝ} {R : ℝ → ℝ} (h : Clock.Data L d a R) :
    Clock.matched L a R 0 = a 0 := by
  have hz : (0 : ℝ) ∈ Clock.source L := by constructor <;> linarith only [h.length]
  have hi : Clock.inverse L R 0 = 0 := by simpa [Clock.time,h.initial] using h.inverse_time hz
  rw [Clock.matched, hi]

theorem exists_gain_close {R : ℕ → ℝ → ℝ} {M : ℝ}
    (hl : Tendsto L atTop atTop)
    (h : ∀ n, Clock.Close M (3/2) (L n) (ε n) (A n) (R n))
    (hs : ∀ n, Clock.error M (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => Clock.error M (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0))
    (hu : ∀ n, ContinuousOn (fun u => (A n u).U) (Clock.window (L n)))
    (hc : ∀ n, ContinuousOn (fun u => (A n u).c) (Clock.window (L n)))
    (he : ∀ n, ContinuousOn (fun u => (A n u).e) (Clock.window (L n)))
    (hn : ∀ n, ContinuousOn (fun u => (A n u).N) (Clock.window (L n))) :
    ∃ U : ℕ → ℝ → Op,
      (∀ n, IsTransfer (generator (Clock.matched (L n) (A n) (R n)) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (U n 0 (incoming (L n))))
        atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n) (U n 0 (incoming (L n)))) atTop atTop := by
  obtain ⟨U,hU,hs',hd'⟩ := exists_gain
    (A := fun n => Clock.matched (L n) (A n) (R n))
    (ε := fun n => Clock.error M (L n) (ε n))
    hl (fun n => (h n).length) hs hd
    (fun n => regular_matched (h n) (hu n) (hc n) (he n) (hn n))
    (fun n t ht => (h n).near (Icc_subset_Icc_right (h n).length ht))
  have hz (n) := matched_zero (h n).toData
  refine ⟨U, hU, ?_, ?_⟩
  · simpa only [crest, hz] using hs'
  · simpa only [crest, hz] using hd'

/-- Background evolution in the original time. The four comparisons
are made only at the left endpoint of the larger window. -/
structure Initial (L ε : ℝ) (a : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop where
  equations : Background.SolvesOn (fun s => (a s).U) (fun s => (a s).e)
    (fun s => (a s).N) (L+2)
  speed : ContinuousOn (fun s => (a s).c) (Clock.window L)
  dspeed : ∀ s ∈ Ico (-(L+2)) (L+2), |(a s).e| < 1 →
    HasDerivWithinAt (fun u => (a u).c) ((a s).lam * (a s).c) (Ici s) s
  radius : ContinuousOn R (Clock.window L)
  anchor : R 0 = 1
  dradius : ∀ u ∈ Clock.source L, HasDerivAt R (-(a u).c / (1-(a u).e^2)) u
  shear : ‖(a (-(L+2))).U - Background.taub (3/2) (-(L+2))‖ ≤ ε
  tilt : |(a (-(L+2))).e| ≤ ε
  twist : |(a (-(L+2))).N| ≤ ε
  initialSpeed : |(a (-(L+2))).c * Real.exp (-(L+2)) - 1| ≤ ε

def initialLoss (L ε : ℝ) :=
  17 * ε * Real.exp ((Background.rate (3/2) + 1) * (L+2))

theorem exists_gain_initial {R : ℕ → ℝ → ℝ}
    (hl : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (h : ∀ n, Initial (L n) (ε n) (A n) (R n))
    (hs : ∀ n, initialLoss (L n) (ε n) ≤ 1/2)
    (hd : Tendsto (fun n => initialLoss (L n) (ε n) * Real.exp (6 * L n)) atTop (𝓝 0)) :
    ∃ U : ℕ → ℝ → Op,
      (∀ n, IsTransfer (generator (Clock.matched (L n) (A n) (R n)) (L n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * crest (A n) (L n) (U n 0 (incoming (L n))))
        atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => crest (A n) (L n) (U n 0 (incoming (L n)))) atTop atTop := by
  have hnum : 8 + 4*(3/2 : ℝ)^2 = 17 := by norm_num
  have H (n) := Clock.of_initial (M := 3/2) (m := 3/2) (A := A n) (R := R n)
    (by norm_num) (hL n) (h n).equations (h n).speed (h n).dspeed
    (h n).radius (h n).anchor (h n).dradius (h n).shear (h n).tilt (h n).twist
    (h n).initialSpeed (by rw [hnum]; exact hs n)
  exact exists_gain_close (M := 3/2)
    (ε := fun n => Background.error (3/2) (ε n) (L n + 2))
    hl (fun n => (H n).1) (fun n => (H n).2)
    (by simpa only [Clock.error_eq, hnum, initialLoss] using hd)
    (fun n => (h n).equations.contU) (fun n => (h n).speed)
    (fun n => (h n).equations.conte) (fun n => (h n).equations.contN)

end Transition.PhysicalGain
