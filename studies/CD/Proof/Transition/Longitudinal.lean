module
public import Transition.WallSolutions
public import Transition.ShearScalar
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Longitudinal
open Wall Shear Filter Set
open scoped Topology Real

/-! Small-argument behavior of all real order-zero oscillator solutions.
The decreasing energy controls the velocity and the scaled value at
the same time, so that the acceleration has an exponential majorant. -/

variable {f : ℝ → Jet} {s t : ℝ}

def energy (f : ℝ → Jet) (t : ℝ) :=
  (f t).rate^2 + (Real.exp (-t)*(f t).val)^2

lemma exponential (t : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-t)) t := by
  simpa using (hasDerivAt_id' t).neg.exp

lemma energy_deriv (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (t : ℝ) :
    HasDerivAt (energy f) (-2*(Real.exp (-t)*(f t).val)^2) t := by
  convert! ((hf t).2.pow 2).add (((exponential t).mul (hf t).1).pow 2) using 1
  simp only [Pi.mul_apply]
  ring

lemma decreasing (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) :
    Antitone (energy f) := by
  apply antitone_of_deriv_nonpos (fun t => (energy_deriv hf t).differentiableAt)
  intro t
  rw [(energy_deriv hf t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)

lemma bounds (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (hst : s ≤ t) :
    |(f t).rate| ≤ √(energy f s) ∧ |Real.exp (-t)*(f t).val| ≤ √(energy f s) := by
  have he := decreasing hf hst
  exact ⟨Real.abs_le_sqrt ((le_add_of_nonneg_right (sq_nonneg _)).trans he),
    Real.abs_le_sqrt ((le_add_of_nonneg_left (sq_nonneg _)).trans he)⟩

theorem linear_bound (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (hst : s ≤ t) :
    |(f t).val| ≤ |(f s).val| + √(energy f s) * (t-s) := by
  have he : ‖(f t).val - (f s).val‖ ≤ √(energy f s) * (t-s) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (a := s) (b := t)
      (fun x _ => (hf x).1.hasDerivWithinAt)
      (fun x hx => by rw [Real.norm_eq_abs]; exact (bounds hf hx.1).1)
      t ⟨hst,le_rfl⟩
  rw [Real.norm_eq_abs] at he
  calc
    _ = |(f s).val + ((f t).val - (f s).val)| := by rw [add_sub_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add_right he _)

theorem slow (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) :
    Slow (fun t => (f t).val) := by
  apply Asymptotics.IsBigO.of_bound (|(f 0).val| + √(energy f 0))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp only [Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < 1 + t by positivity),abs_one,mul_one]
  rw [div_le_iff₀ (by positivity)]
  have he := linear_bound hf ht
  nlinarith [Real.sqrt_nonneg (energy f 0),mul_nonneg ht (abs_nonneg (f 0).val)]

def lower (f : ℝ → Jet) (s t : ℝ) := (f t).rate - √(energy f s) * Real.exp (-t)

lemma lower_mono (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (s : ℝ) :
    MonotoneOn (lower f s) (Ici s) := by
  have hd (x : ℝ) : HasDerivAt (lower f s)
      (Real.exp (-x) * (√(energy f s) - Real.exp (-x)*(f x).val)) x := by
    convert! (hf x).2.sub ((exponential x).const_mul (√(energy f s))) using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ici s)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv]
  exact mul_nonneg (Real.exp_pos _).le
    (sub_nonneg.mpr ((le_abs_self _).trans (bounds hf (interior_subset hx)).2))

theorem rate_limit (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (s : ℝ) :
    ∃ a : ℝ, lower f s s ≤ a ∧ Tendsto (fun t => (f t).rate) atTop (𝓝 a) := by
  let g := fun t => lower f s (max t s)
  have hg : Monotone g := fun _ _ h => lower_mono hf s
    (le_max_right _ _) (le_max_right _ _) (max_le_max_right _ h)
  have hB : BddAbove (range g) := by
    refine ⟨√(energy f s), ?_⟩
    rintro _ ⟨t,rfl⟩
    exact (sub_le_self _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).trans
      ((le_abs_self _).trans (bounds hf (le_max_right t s)).1)
  refine ⟨⨆ i, g i, ?_, ?_⟩
  · simpa only [g,max_self] using le_ciSup hB s
  · have he := (tendsto_atTop_ciSup hg hB).add
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (√(energy f s)))
    rw [mul_zero,add_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    simp [g,lower,max_eq_left ht]

theorem exists_limit (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) :
    ∃ a : ℝ, Long f a := by
  obtain ⟨a,_,ha⟩ := rate_limit hf 0
  exact ⟨a,slow hf,ha⟩

/-- For initial position zero and velocity one, the integrated
acceleration costs at most exp(-2s)/4 on the whole half-line.
The comparison primitive is exp(-2t) ((t-s)/2+1/4). -/
theorem unit_rate_bound (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t)
    (hs : f s = ⟨0,1⟩) (hst : s ≤ t) :
    |(f t).rate - 1| ≤ Real.exp (-2*s) / 4 := by
  let g := fun x => (f x).rate - Real.exp (-x)^2 * ((x-s)/2+1/4)
  have hd (x : ℝ) : HasDerivAt g (Real.exp (-x)^2 * (x-s-(f x).val)) x := by
    have hu := ((((hasDerivAt_id' x).sub_const s).div_const 2).add_const (1/4:ℝ))
    convert! (hf x).2.sub (((exponential x).pow 2).mul hu) using 1
    simp only [Pi.pow_apply]
    ring
  have hm : MonotoneOn g (Ici s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici s)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hd x).deriv]
    apply mul_nonneg (sq_nonneg _)
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    simpa [energy,hs] using linear_bound hf (show s ≤ x from interior_subset hx)
  have hu : (f t).rate ≤ 1 := by
    apply (le_abs_self _).trans
    simpa [energy,hs] using (bounds hf hst).1
  have he := hm (show s ∈ Ici s from le_rfl) hst hst
  simp only [g,hs] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hu),show -2*s = -s + -s by ring,Real.exp_add]
  have hp : 0 ≤ Real.exp (-t)^2 * ((t-s)/2+1/4) := by
    have := sub_nonneg.mpr hst
    positivity
  linarith

theorem unit_rate_limit (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t)
    (hs : f s = ⟨0,1⟩) :
    ∃ a : ℝ, |a - 1| ≤ Real.exp (-2*s) / 4 ∧ Long f a := by
  obtain ⟨a,ha⟩ := exists_limit hf
  refine ⟨a,le_of_tendsto ((ha.rate.sub_const 1).abs) ?_,ha⟩
  filter_upwards [eventually_ge_atTop s] with t ht
  exact unit_rate_bound hf hs ht

theorem exists_pos_limit (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t)
    (h₁ : f 1 = ⟨0,1⟩) : ∃ a : ℝ, 0 < a ∧ Long f a := by
  obtain ⟨a,hle,ha⟩ := unit_rate_limit hf h₁
  refine ⟨a,?_,ha⟩
  have he : Real.exp (-2*1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlt : |a - 1| < 1 := hle.trans_lt ((div_lt_one (by norm_num)).mpr (he.trans (by norm_num)))
  linarith only [(abs_lt.mp hlt).1]

theorem small_of_long {a : ℝ} (h : Long f a) : SmallZero (fun z => f (-Real.log z)) a := by
  have ht : Tendsto (fun z : ℝ => -Real.log z) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  refine ⟨?_,h.rate.comp ht⟩
  simpa only [Function.comp_def,sub_eq_add_neg] using Asymptotics.IsBigO.comp_tendsto h.val ht

theorem small_zero (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) :
    ∃ a : ℝ, SmallZero (fun z => f (-Real.log z)) a := by
  obtain ⟨a,ha⟩ := exists_limit hf
  exact ⟨a,small_of_long ha⟩

theorem small_zero_pos (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t)
    (h₁ : f 1 = ⟨0,1⟩) :
    ∃ a : ℝ, 0 < a ∧ SmallZero (fun z => f (-Real.log z)) a := by
  obtain ⟨a,ha,hf'⟩ := exists_pos_limit hf h₁
  exact ⟨a,ha,small_of_long hf'⟩

end Transition.Longitudinal
