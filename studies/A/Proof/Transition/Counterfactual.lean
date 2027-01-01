module
public import Transition.Measured
public import Transition.WallExistence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Counterfactual
open Set Wall Wave Readout Filter Real
open scoped Topology

/-! Compare the signed readout of the measured Taub mode with the
incoming Kasner evolution. The latter uses T = -1 and S = 0 for
the entire interval. Both evolutions start from the same four canonical
coordinates (p,p′,w,ρ) at z = 1. Only the free longitudinal energy
enters the estimate. -/

variable {κ t : ℝ} {y : ℝ → Quad}

def Free (κ : ℝ) (y : ℝ → Quad) : Prop :=
  ∀ t ∈ Icc (log κ) 0,
    WallAt (3/2) (fun _ => -1) (fun _ => 0) (waveNumber κ) y t

def Matched (κ : ℝ) (y : ℝ → Quad) : Prop :=
  y (log κ) = data κ (log κ) ∧ Free κ y

theorem profile (hk : 0 < κ) (t : ℝ) :
    ProfileAt (3/2) (fun _ => -1) (fun _ => 0) (waveNumber κ) t := by
  refine ⟨?_,?_, Crest.frequency_deriv κ t, by norm_num, (waveNumber_pos hk t).ne'⟩
  · simpa using hasDerivAt_const t (-1 : ℝ)
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- The comparison equation has an actual solution for the full initial
vector, with the two transverse components matched as well. -/
theorem exists_matched (hk : 0 < κ) : ∃ y, Matched κ y := by
  have hc : Continuous (waveNumber κ) := by unfold waveNumber; fun_prop
  obtain ⟨b,hb,hf⟩ := frame_exists (3/2) hc
  let c := Hinv (3/2) (-1) 0 (waveNumber κ (log κ)) (b (log κ)) (data κ (log κ))
  refine ⟨fun t => H (3/2) (-1) 0 (waveNumber κ t) (b t) c, ?_,
    fun t _ => H_deriv (profile hk t) (hf t) c⟩
  exact H_Hinv (3/2) (profile hk (log κ)).unit (profile hk (log κ)).freq
    (frame_valid hf hb _) _

def freeMode (κ : ℝ) (y : ℝ → Quad) (t : ℝ) :=
  liftWall (3/2) (-1) 0 (waveNumber κ t)
    (fromWall (3/2) (-1) 0 (waveNumber κ t) (y t))

/-- The free mode obeys the corresponding momentum constraint and
first-order equations in the measured variables. -/
theorem free_constrained (hk : 0 < κ) (hy : Free κ y) (ht : t ∈ Icc (log κ) 0) :
    let a := bg (3/2) (-1) 0
    let ω := Complex.I * waveNumber κ t
    a.lin ω (freeMode κ y t) = 0 ∧
    HasDerivAt (freeMode κ y) (a.rhs ω (freeMode κ y t)) t := by
  have hp := profile hk t
  exact ⟨momentum _ _ _ _ _ hp.unit, lift_deriv hp (fromWall_deriv hp (hy t ht))⟩

def freeSignal (κ : ℝ) (y : ℝ → Quad) : ℝ :=
  let v := freeMode κ y 0
  Neg.neg (observed (bg (3/2) (-1) 0) (Complex.I * κ) v.1 v.2.1 v.2.2).im

theorem freeSignal_eq (hk : 0 < κ) (y : ℝ → Quad) :
    freeSignal κ y = -(κ * (5/2) * y 0 1) := by
  have hh : phiRate (bg (3/2) (-1) 0) = 0 := by
    simp [phiRate,phiFirst,bg,Tilt.dot,Tilt.Base.B,Tilt.unmix,Tilt.mix,
      Tilt.Base.e,Tilt.F]
  have hp := profile hk 0
  simp only [freeSignal, observed, hh, zero_div, zero_mul, sub_zero, freeMode,
    liftWall, toWall_fromWall hp.unit hp.freq]
  simp [bg,phiFirst,embed,Tilt.dot]
  ring

def energy (κ : ℝ) (y : ℝ → Quad) (t : ℝ) :=
  (y t 1)^2 + (waveNumber κ t * y t 0)^2

theorem energy_deriv (κ : ℝ) (hy : Free κ y) (ht : t ∈ Icc (log κ) 0) :
    HasDerivAt (energy κ y) (-2 * (waveNumber κ t * y t 0)^2) t := by
  obtain ⟨hp,hq,_⟩ := wall_components.mp (hy t ht)
  have hz : HasDerivAt (waveNumber κ) (-waveNumber κ t) t := Crest.frequency_deriv κ t
  convert! (hq.pow 2).add ((hz.fun_mul hp).pow 2) using 1
  ring

theorem energy_le (hk : 0 < κ) (h1 : κ ≤ 1) (hy : Free κ y) :
    energy κ y 0 ≤ energy κ y (log κ) := by
  have hlog := Real.log_nonpos hk.le h1
  have h : AntitoneOn (energy κ y) (Icc (log κ) 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun t ht => (energy_deriv κ hy ht).continuousAt.continuousWithinAt)
      (fun t ht => (energy_deriv κ hy (interior_subset ht)).hasDerivWithinAt)
    intro t _
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
  exact h ⟨le_rfl,hlog⟩ ⟨hlog,le_rfl⟩ hlog

/-- At the matching time the two longitudinal components each carry
a factor of sech((3/2) log κ). The other two components are unrestricted
by this estimate. -/
theorem incoming_energy (hk : 0 < κ)
    (hp : y (log κ) 0 = data κ (log κ) 0) (hd : y (log κ) 1 = data κ (log κ) 1) :
    energy κ y (log κ) ≤ 53 * taubS (3/2) (log κ)^2 := by
  let T := taubT (3/2) (log κ)
  let S := taubS (3/2) (log κ)
  have hT : |T| ≤ 1 := by
    have hu : S^2+T^2 = 1 := taub_unit _ _
    nlinarith only [sq_abs T, hu, sq_nonneg S]
  have hv : |Crest.V 1| ≤ 2 := by
    simp only [Crest.V, Real.sqrt_one, one_mul, div_one]
    exact (abs_add_le ..).trans (by linarith [abs_cos_le_one 1, abs_sin_le_one 1])
  have hdv : |Crest.Vdot 1| ≤ 4 := by
    simp only [Crest.Vdot, Real.sqrt_one, one_mul]
    refine (abs_sub ..).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    linarith only [hv, abs_cos_le_one 1]
  have hb : |3/2*T*Crest.V 1 - Crest.Vdot 1| ≤ 7 := by
    refine (abs_sub ..).trans ?_
    rw [mul_assoc, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
    linarith only [hv, hdv, mul_le_mul_of_nonneg_right hT (abs_nonneg (Crest.V 1))]
  have hf : waveNumber κ (log κ) = 1 := Crest.frequency_log hk
  rw [energy, hp, hd]
  unfold data Wave.seed
  rw [hf, Crest.incoming_eq, one_mul]
  change (S * (3/2*T*Crest.V 1 - Crest.Vdot 1))^2 + (-S * Crest.V 1)^2 ≤ 53 * S^2
  rw [mul_pow, mul_pow, neg_sq, ← mul_add, mul_comm 53]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hs {u d : ℝ} (h : |u| ≤ d) : u^2 ≤ d^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  linarith only [hs hv, hs hb]

theorem incoming_sech (hk : 0 < κ) :
    taubS (3/2) (log κ) ≤ 2 * κ * √κ := by
  have he : exp (3/2 * log κ) = κ * √κ := by
    rw [show (3:ℝ)/2 * log κ = log κ + log κ * (1/2) by ring, exp_add,
      exp_log hk, sqrt_eq_rpow, rpow_def_of_pos hk]
  rw [mul_assoc, ← he, taubS, inv_le_iff_one_le_mul₀ (cosh_pos _), cosh_eq, exp_neg]
  have h := exp_pos (3/2 * log κ)
  field_simp
  nlinarith

theorem free_bound_of_longitudinal (hk : 0 < κ) (h1 : κ ≤ 1) (hy : Free κ y)
    (hp : y (log κ) 0 = data κ (log κ) 0) (hd : y (log κ) 1 = data κ (log κ) 1) :
    |freeSignal κ y| ≤ 5 * √53 * κ^2 * √κ := by
  have he := (energy_le hk h1 hy).trans (incoming_energy hk hp hd)
  have hs : 0 ≤ taubS (3/2) (log κ) := (inv_pos.mpr (cosh_pos _)).le
  have hv : |y 0 1| ≤ √53 * taubS (3/2) (log κ) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 53)]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans he
  rw [freeSignal_eq hk, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < κ * (5/2))]
  calc
    _ ≤ κ * (5/2) * (√53 * (2 * κ * √κ)) := by
      exact mul_le_mul_of_nonneg_left
        (hv.trans (mul_le_mul_of_nonneg_left (incoming_sech hk) (sqrt_nonneg _))) (by positivity)
    _ = _ := by ring

/-- The same bound in the canonical comparison, where all four data match. -/
theorem free_bound (hk : 0 < κ) (h1 : κ ≤ 1) (hy : Matched κ y) :
    |freeSignal κ y| ≤ 5 * √53 * κ^2 * √κ :=
  free_bound_of_longitudinal hk h1 hy.2 (by rw [hy.1]) (by rw [hy.1])

/-- The clock is regular on the incoming Kasner reference. -/
theorem free_clock : chiRate (bg (3/2) (-1) 0) = (37 : ℂ)/8 := by
  norm_num [chi_rate_eq, bg, Tilt.dot]

/-- At z = 1 the shared canonical vector is embedded separately in
each background. The frame-dependent fourth derivative component can
therefore differ even though all four canonical entries are identical. -/
theorem incoming_frames (hk : 0 < κ) (hy : Matched κ y) :
    (freeMode κ y (log κ)).1 = embed (3/2) 0 1 (data κ (log κ)) ∧
    (state κ (log κ)).1 =
      embed (3/2) (taubS (3/2) (log κ)) 1 (data κ (log κ)) := by
  have hp := profile hk (log κ)
  have hz : waveNumber κ (log κ) = 1 := Crest.frequency_log hk
  constructor
  · simp only [freeMode, liftWall, toWall_fromWall hp.unit hp.freq]
    rw [hz, hy.1]
  · change embed _ _ (waveNumber κ (log κ)) (data κ (log κ)) = _
    rw [hz]

theorem envelope_limit :
    Tendsto (fun κ : ℝ => 5 * √53 * κ^2 * √κ) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun κ : ℝ => 5 * √53 * κ^2 * √κ) := by fun_prop
  exact (hc.tendsto' 0 _ (by norm_num)).mono_left nhdsWithin_le_nhds

section Limits
variable {ι : Type*} {l : Filter ι} {k : ι → ℝ} {Y : ι → ℝ → Quad}

/-- Arbitrary moving windows and arbitrary choices of matched free solutions. -/
theorem free_limit (hk : Tendsto k l (𝓝[>] 0)) (hy : ∀ᶠ i in l, Matched (k i) (Y i)) :
    Tendsto (fun i => freeSignal (k i) (Y i)) l (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ (envelope_limit.comp hk)
  filter_upwards [hk.eventually (Ioo_mem_nhdsGT zero_lt_one), hy] with i hi hi'
  exact free_bound hi.1 hi.2.le hi'

theorem excess_limit (hk : Tendsto k l (𝓝[>] 0)) (hy : ∀ᶠ i in l, Matched (k i) (Y i)) :
    Tendsto (fun i => √(k i) * (signal (k i) - freeSignal (k i) (Y i)))
      l (𝓝 (111/50)) ∧
    Tendsto (fun i => signal (k i) - freeSignal (k i) (Y i)) l atTop := by
  have hf := free_limit hk hy
  constructor
  · have hs := (one_pass.2.1.comp hk).sub ((tendsto_nhdsWithin_iff.mp hk).1.sqrt.mul hf)
    simpa only [Real.sqrt_zero, zero_mul, sub_zero, Function.comp_def, mul_sub] using hs
  · simpa only [sub_eq_add_neg, Function.comp_def] using
      (one_pass.2.2.comp hk).atTop_add hf.neg

end Limits

private theorem uniform_of_eventually {P : ℝ → Prop} (h : ∀ᶠ κ in 𝓝[>] (0:ℝ), P κ) :
    ∃ δ > 0, ∀ κ ∈ Ioo 0 δ, P κ := by
  obtain ⟨δ,hδ,hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  exact ⟨δ,hδ,fun _ hu => hi hu⟩

/-- A single frequency cutoff works for every free solution with the
same canonical input. The signed wall signal exceeds the absolute free
signal by any prescribed margin and has the stated scaled excess. -/
theorem uniform_excess (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ κ ∈ Ioo 0 δ,
      (1/2 ≤ ‖data κ (log κ)‖ ∧ ‖data κ (log κ)‖ ≤ 7) ∧
      (∃ y, Matched κ y) ∧
      ∀ y, Matched κ y →
        |freeSignal κ y| ≤ 5 * √53 * κ^2 * √κ ∧
        M + |freeSignal κ y| < signal κ ∧
        |√κ * (signal κ - freeSignal κ y) - 111/50| < ε := by
  have hs : Tendsto (fun κ : ℝ => √κ) (𝓝[>] 0) (𝓝 0) :=
    (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left nhdsWithin_le_nhds
  have hsmall := hs.mul envelope_limit
  rw [zero_mul] at hsmall
  have hε' := half_pos hε
  apply uniform_of_eventually
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
    envelope_limit.eventually_lt_const zero_lt_one, one_pass.2.2.eventually (eventually_gt_atTop (M+1)),
    hsmall.eventually_lt_const hε', Metric.tendsto_nhds.mp one_pass.2.1 (ε/2) hε']
    with κ hk hb hw hsm hlim
  refine ⟨(one_pass.1 κ hk.1).1, exists_matched hk.1, fun y hy => ?_⟩
  have h := free_bound hk.1 hk.2.le hy
  refine ⟨h, (add_lt_add_right (h.trans_lt hb) M).trans hw, ?_⟩
  rw [Real.dist_eq] at hlim
  rw [mul_sub, sub_right_comm]
  refine (abs_sub ..).trans_lt ?_
  rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have he := (mul_le_mul_of_nonneg_left h (sqrt_nonneg κ)).trans_lt hsm
  linarith only [hlim, he]

theorem strict_excess :
    ∃ δ > 0, ∀ κ ∈ Ioo 0 δ,
      (∃ y, Matched κ y) ∧ ∀ y, Matched κ y → |freeSignal κ y| < signal κ := by
  obtain ⟨δ,hδ,ha⟩ := uniform_excess 0 1 zero_lt_one
  refine ⟨δ,hδ, fun κ hk => ?_⟩
  obtain ⟨_,he,h⟩ := ha κ hk
  exact ⟨he, fun y hy => by simpa using (h y hy).2.1⟩

end Transition.Counterfactual
