module
public import Transition.WallSolutions
public import Transition.ShearScalar
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section
namespace Transition.Transverse
open Filter Set Real Wall Shear
open scoped Topology

/-! Small-argument behavior of all positive-order scalar jets.
After factoring out the growing solution, an energy is decreasing once
the squared frequency is at most four times the squared order.
The remaining derivative then admits an exponential barrier. -/

variable {m r t T M C : ℝ} {f : ℝ → Jet}

private def Y (m : ℝ) (f : ℝ → Jet) (t : ℝ) := X (decay m t) (f t)
private def D (m : ℝ) (f : ℝ → Jet) (t : ℝ) := Xdot m (decay m t) (f t)
private def energy (m : ℝ) (f : ℝ → Jet) (t : ℝ) :=
  (D m f t + m * Y m f t)^2 + m^2 * (Y m f t)^2

private lemma decrease {g a : ℝ → ℝ} (hd : ∀ s, HasDerivAt g (a s) s)
    (hn : ∀ s, T ≤ s → a s ≤ 0) : AntitoneOn g (Ici T) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hn s (interior_subset hs))

private lemma decay_deriv (m t : ℝ) :
    HasDerivAt (decay m) (-m * decay m t) t := by
  convert! (((hasDerivAt_id' t).const_mul m).neg.exp) using 1
  simp [decay, mul_comm]

private lemma scaled
    (hf : JetAt (m^2 - exp (-t)^2) f t) :
    HasDerivAt (Y m f) (D m f t) t ∧
    HasDerivAt (D m f) (-2*m*D m f t - exp (-t)^2*Y m f t) t := by
  constructor
  · convert! (decay_deriv m t).mul hf.1 using 1
    unfold D Xdot
    ring
  · convert! (decay_deriv m t).mul (hf.2.sub (hf.1.const_mul m)) using 1
    simp only [D, Xdot, Y, X, Pi.sub_apply]
    ring

private lemma energy_deriv
    (hf : JetAt (m^2 - exp (-t)^2) f t) :
    HasDerivAt (energy m f)
      (-2*m*(D m f t)^2 - 2*exp (-t)^2*(D m f t + m*Y m f t)*Y m f t) t := by
  obtain ⟨hy,hd⟩ := scaled hf
  convert! ((hd.add (hy.const_mul m)).pow 2).add ((hy.pow 2).const_mul (m^2)) using 1
  simp only [Pi.add_apply]
  ring

/- The signed energy derivative satisfies
   2m E' = -(4m²-q) D² - q(D+2mY)²,  q = exp(-t)². -/
private lemma energy_antitone (hm : 0 < m)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t) (hT : exp (-T)^2 ≤ 4*m^2) :
    AntitoneOn (energy m f) (Ici T) := by
  apply decrease (fun s => energy_deriv (hf s))
  intro s hs
  have hq : exp (-s)^2 ≤ 4*m^2 :=
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg hs)) 2).trans hT
  apply nonpos_of_mul_nonpos_right _ (show 0 < 2*m by positivity)
  have h₁ := mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg (D m f s))
  have h₂ := mul_nonneg (sq_nonneg (exp (-s))) (sq_nonneg (D m f s + 2*m*Y m f s))
  linarith only [h₁, h₂]

private lemma value_bound (hm : 0 < m)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t) (hT : exp (-T)^2 ≤ 4*m^2)
    (hC : 0 ≤ C) (hE : energy m f T ≤ m^2 * (m*C)^2) {s : ℝ} (hs : T ≤ s) :
    |Y m f s| ≤ m*C := by
  have he : energy m f s ≤ energy m f T :=
    energy_antitone hm hf hT self_mem_Ici hs hs
  have hsq : (Y m f s)^2 ≤ (m*C)^2 := by
    refine le_of_mul_le_mul_left ?_ (sq_pos_of_pos hm)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (he.trans hE)
  simpa only [abs_of_nonneg (mul_nonneg hm.le hC)] using sq_le_sq.mp hsq

/- The signed differences from the barrier are multiplied by exp(2ms).
This proves both comparisons without dividing by the amplitude. -/
private lemma barrier {w b : ℝ → ℝ} (hrm : r ≤ m) (hC : 0 ≤ C)
    (hw : ∀ s, HasDerivAt w (-2*m*w s + b s) s)
    (hb : ∀ s, T ≤ s → b s ≤ m*C * decay r s)
    (hi : w T ≤ C * decay r T) {s : ℝ} (hs : T ≤ s) :
    w s ≤ C * decay r s := by
  let G := fun s => decay (-2*m) s * (w s - C*decay r s)
  let A := fun s => decay (-2*m) s * (b s - (2*m-r)*C*decay r s)
  have hd (t : ℝ) : HasDerivAt G (A t) t := by
    convert! (decay_deriv (-2*m) t).mul ((hw t).sub ((decay_deriv r t).const_mul C)) using 1
    simp only [Pi.sub_apply, A]
    ring
  have H : AntitoneOn G (Ici T) := by
    apply decrease hd
    intro t ht
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    apply sub_nonpos.mpr
    exact (hb t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hC) (exp_pos _).le)
  have hz : G T ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.mpr hi)
  have h₁ : G s ≤ 0 := (H self_mem_Ici hs hs).trans hz
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h₁ (exp_pos _))

private lemma rate_bound (hm : 0 < m) (hrm : r ≤ m) (hr : r ≤ 1) (hC : 0 ≤ C)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t) (hT₀ : 0 ≤ T)
    (hy : ∀ s, T ≤ s → |Y m f s| ≤ m*C)
    (hi : |D m f T| ≤ C * decay r T) {s : ℝ} (hs : T ≤ s) :
    |D m f s| ≤ C * decay r s := by
  have hforce (t : ℝ) (ht : T ≤ t) : |exp (-t)^2*Y m f t| ≤ m*C * decay r t := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (exp (-t))), mul_comm]
    refine mul_le_mul (hy t ht) ?_ (sq_nonneg _) (mul_nonneg hm.le hC)
    rw [pow_two, ← exp_add, decay, exp_le_exp]
    have := mul_le_mul_of_nonneg_right hr (hT₀.trans ht)
    linarith
  apply abs_le.mpr
  constructor
  · rw [neg_le]
    apply barrier (b := fun t => exp (-t)^2*Y m f t) (w := fun t => -D m f t)
      hrm hC _ (fun t ht => (le_abs_self _).trans (hforce t ht)) ((neg_le_abs _).trans hi) hs
    intro t
    convert! (scaled (hf t)).2.neg using 1
    ring
  · apply barrier (b := fun t => -(exp (-t)^2*Y m f t)) hrm hC _
      (fun t ht => (neg_le_abs _).trans (hforce t ht)) ((le_abs_self _).trans hi) hs
    intro t
    exact (scaled (hf t)).2

private lemma rate_fast (hr : 0 < r)
    (hD : ∀ s, T ≤ s → |D m f s| ≤ C * decay r s) : Fast (D m f) := by
  have ht : Tendsto (fun s => C * ((1+s)*decay r s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto _ _ _ from decay_fast hr).const_mul C
  have he : ∀ᶠ s in atTop, |(1+s)*D m f s| ≤ C * ((1+s)*decay r s) := by
    filter_upwards [eventually_ge_atTop T, eventually_ge_atTop (0 : ℝ)] with s hst hs
    have h₁ : 0 ≤ 1 + s := by linarith
    rw [abs_mul, abs_of_nonneg h₁, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hD s hst) h₁
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (.of_forall fun _ => abs_nonneg _) he

private lemma scaled_limit (hr : 0 < r)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t)
    (hD : ∀ s, T ≤ s → |D m f s| ≤ C * decay r s)
    (hy : ∀ s, T ≤ s → |Y m f s| ≤ M) (hC : 0 ≤ C) :
    ∃ a : ℝ, Y m f T - C/r * decay r T ≤ a ∧ Shear.Trans m f a := by
  let G := fun s => Y m f s + C/r * decay r s
  have hu : AntitoneOn G (Ici T) := by
    apply decrease (a := fun s => D m f s - C * decay r s)
    · intro s
      convert! (scaled (hf s)).1.add ((decay_deriv r s).const_mul (C/r)) using 1
      field_simp
      ring
    · exact fun s hs => sub_nonpos.mpr ((le_abs_self _).trans (hD s hs))
  have hl : AntitoneOn (fun s => -Y m f s + C/r * decay r s) (Ici T) := by
    apply decrease (a := fun s => -D m f s - C * decay r s)
    · intro s
      convert! (scaled (hf s)).1.neg.add ((decay_deriv r s).const_mul (C/r)) using 1
      field_simp
      ring
    · exact fun s hs => sub_nonpos.mpr ((neg_le_abs _).trans (hD s hs))
  let H := fun s => G (max s T)
  have ha : Antitone H := fun s t hst =>
    hu (le_max_right s T) (le_max_right t T) (max_le_max_right T hst)
  have hb : BddBelow (range H) := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact (abs_le.mp (hy _ (le_max_right s T))).1.trans (le_add_of_nonneg_right
      (mul_nonneg (div_nonneg hC hr.le) (exp_pos _).le))
  have hlim : Tendsto G atTop (𝓝 (⨅ s, H s)) := by
    refine (tendsto_atTop_ciInf ha hb).congr' ?_
    filter_upwards [eventually_ge_atTop T] with s hs
    simp only [H,max_eq_left hs]
  have hz : Tendsto (fun s => C/r * decay r s) atTop (𝓝 0) := by
    simpa only [mul_zero] using (decay_zero hr).const_mul (C/r)
  have hY : Tendsto (Y m f) atTop (𝓝 (⨅ s, H s)) := by
    simpa only [G, add_sub_cancel_right, sub_zero] using hlim.sub hz
  refine ⟨_, ?_, hY, rate_fast hr hD⟩
  have hn := hY.sub hz
  rw [sub_zero] at hn
  apply ge_of_tendsto hn
  filter_upwards [eventually_ge_atTop T] with s hs
  have := hl self_mem_Ici hs hs
  linarith

private lemma convergence (hm : 0 < m) (hr : 0 < r) (hrm : r ≤ m) (hr₁ : r ≤ 1)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t)
    (hT₀ : 0 ≤ T) (hT : exp (-T)^2 ≤ 4*m^2) (hC : 0 ≤ C)
    (hE : energy m f T ≤ m^2 * (m*C)^2) (hi : |D m f T| ≤ C * decay r T) :
    ∃ a : ℝ, Y m f T - C/r * decay r T ≤ a ∧ Shear.Trans m f a := by
  have hy : ∀ s, T ≤ s → |Y m f s| ≤ m*C := fun _ hs => value_bound hm hf hT hC hE hs
  exact scaled_limit hr hf (fun _ hs => rate_bound hm hrm hr₁ hC hf hT₀ hy hi hs) hy hC

private lemma late (hm : 0 < m) :
    ∀ᶠ T : ℝ in atTop, 0 ≤ T ∧ exp (-T)^2 ≤ 4*m^2 := by
  have h : Tendsto (fun s : ℝ => exp (-s)^2) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.pow 2
  exact (eventually_ge_atTop (0 : ℝ)).and (h.eventually_le_const (by positivity))

/-- The order-m oscillator has a scaled limit. The scaled derivative
converges to zero even after multiplication by 1+t. -/
theorem exists_limit (hm : 0 < m)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t) :
    ∃ a : ℝ, Shear.Trans m f a := by
  let r := min m 1
  have hr : 0 < r := lt_min hm one_pos
  obtain ⟨T, hT₀, hT⟩ := (late hm).exists
  let C := max (√(energy m f T) / m^2) (|D m f T| / decay r T)
  have hc : 0 ≤ C :=
    le_trans (div_nonneg (sqrt_nonneg _) (sq_nonneg _)) (le_max_left _ _)
  have he : energy m f T ≤ m^2 * (m*C)^2 := by
    have h₁ : √(energy m f T) ≤ C * m^2 :=
      (div_le_iff₀ (sq_pos_of_pos hm)).mp (le_max_left _ _)
    have h₂ : 0 ≤ energy m f T := by unfold energy; positivity
    have h₃ := pow_le_pow_left₀ (sqrt_nonneg _) h₁ 2
    rw [sq_sqrt h₂] at h₃
    exact h₃.trans_eq (by ring)
  have hi : |D m f T| ≤ C * decay r T :=
    (div_le_iff₀ (show 0 < decay r T from exp_pos _)).mp (le_max_right _ _)
  obtain ⟨a, _, ha⟩ := convergence hm hr (min_le_left _ _) (min_le_right _ _) hf hT₀ hT hc he hi
  exact ⟨a, ha⟩

/-- At every sufficiently late initial time the growing free data
(1,m) have strictly positive scaled limit. -/
theorem exists_pos_limit (hm : 0 < m) :
    ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → Jet,
      (∀ t, JetAt (m^2 - exp (-t)^2) f t) → f T = ⟨1,m⟩ →
      ∃ a : ℝ, 0 < a ∧ Shear.Trans m f a := by
  let r := min m 1
  have hr : 0 < r := lt_min hm one_pos
  have hlate : ∀ᶠ T : ℝ in atTop, decay r T < m*r/2 :=
    (decay_zero hr).eventually_lt_const (by positivity)
  filter_upwards [late hm, hlate] with T ht hsmall
  intro f hf hinit
  have hy : Y m f T = decay m T := by simp [Y,X,hinit]
  have hd : D m f T = 0 := by simp [D,Xdot,hinit]
  have hp : 0 < decay m T := exp_pos _
  let C := 2*decay m T / m
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have he : energy m f T ≤ m^2 * (m*C)^2 := by
    rw [energy,hy,hd, show m*C = 2*decay m T by unfold C; field_simp]
    nlinarith [sq_nonneg (m * decay m T)]
  have hi : |D m f T| ≤ C * decay r T := by
    rw [hd,abs_zero]
    exact mul_nonneg hc (exp_pos _).le
  obtain ⟨a,ha,hl⟩ := convergence hm hr (min_le_left _ _) (min_le_right _ _) hf
    ht.1 ht.2 hc he hi
  refine ⟨a,lt_of_lt_of_le ?_ ha,hl⟩
  rw [hy,sub_pos]
  unfold C
  field_simp
  linarith

/-- Translate the time-variable conclusion to positive arguments z. -/
theorem small_of_trans {a : ℝ} (h : Shear.Trans m f a) :
    SmallTrans m (fun z => f (-log z)) a := by
  have hl : Tendsto (fun z : ℝ => -log z) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have he : ∀ᶠ z : ℝ in 𝓝[>] 0, decay m (-log z) = z^m := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [decay,rpow_def_of_pos (show 0 < z from hz),mul_neg,neg_neg,mul_comm]
  constructor
  · refine (h.val.comp hl).congr' ?_
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,X,hz]
  · refine ((show Tendsto _ _ _ from h.rate).comp hl).congr' ?_
    filter_upwards [he] with z hz
    simp only [Function.comp_apply,Xdot,hz,sub_eq_add_neg]

/-- Small-argument behavior for every oscillator of strictly positive order. -/
theorem exists_small (hm : 0 < m)
    (hf : ∀ t, JetAt (m^2 - exp (-t)^2) f t) :
    ∃ a : ℝ, SmallTrans m (fun z => f (-log z)) a := by
  obtain ⟨a, ha⟩ := exists_limit hm hf
  exact ⟨a, small_of_trans ha⟩

/-- The nonzero coefficient for growing free data, in positive argument z. -/
theorem exists_pos_small (hm : 0 < m) :
    ∀ᶠ T : ℝ in atTop, ∀ f : ℝ → Jet,
      (∀ t, JetAt (m^2 - exp (-t)^2) f t) → f T = ⟨1,m⟩ →
      ∃ a : ℝ, 0 < a ∧ SmallTrans m (fun z => f (-log z)) a := by
  filter_upwards [exists_pos_limit hm] with T ht
  intro f hf hi
  obtain ⟨a, hp, ha⟩ := ht f hf hi
  exact ⟨a, hp, small_of_trans ha⟩

end Transition.Transverse
