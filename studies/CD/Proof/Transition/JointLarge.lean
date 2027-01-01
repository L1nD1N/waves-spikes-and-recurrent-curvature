module
public import Transition.JointBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter Asymptotics
open scoped Matrix Real Topology

/-! Large local argument for the joint transfer.
The two transverse columns may be attenuated at different rates. We control
the mixed value-rate products without requiring a limiting oscillatory phase. -/

variable {m : ℝ} {b : ℝ → Frame} {κ L z : ℕ → ℝ} {l : Filter ℕ}

private structure BoundedJet (l : Filter ℕ) (z : ℕ → ℝ) (f : ℕ → Jet) : Prop where
  val : (fun i => √(z i) * (f i).val) =O[l] (fun _ => (1 : ℝ))
  rate : (fun i => (f i).rate / √(z i)) =O[l] (fun _ => (1 : ℝ))

private structure SmallJet (l : Filter ℕ) (z : ℕ → ℝ) (f : ℕ → Jet) : Prop where
  val : Tendsto (fun i => √(z i) * (f i).val) l (𝓝 0)
  rate : Tendsto (fun i => (f i).rate / √(z i)) l (𝓝 0)

variable {f g : ℕ → Jet} {p q : ℕ → Pair} {a : ℕ → ℝ}

private lemma bounded_jet {F : ℝ → Jet} (h : Oscillatory F) (hz : Tendsto z l atTop) :
    BoundedJet l z (fun i => F (z i)) :=
  ⟨IsBigO.comp_tendsto h.val hz, IsBigO.comp_tendsto h.rate hz⟩

private lemma BoundedJet.eval (hj : BoundedJet l z (fun i => (p i).J))
    (hy : BoundedJet l z (fun i => (p i).Y)) (u v : ℝ) :
    BoundedJet l z (fun i => (p i).eval u v) := by
  constructor
  · have h := (hj.val.const_mul_left u).add (hy.val.const_mul_left v)
    exact h.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring) (.refl _ _)
  · have h := (hj.rate.const_mul_left u).add (hy.rate.const_mul_left v)
    exact h.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring) (.refl _ _)

private lemma SmallJet.eval (hj : SmallJet l z (fun i => (q i).J))
    (hy : SmallJet l z (fun i => (q i).Y)) (u v : ℝ) :
    SmallJet l z (fun i => (q i).eval u v) := by
  constructor
  · have h := (hj.val.const_mul u).add (hy.val.const_mul v)
    simp only [mul_zero, add_zero] at h
    exact h.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring)
  · have h := (hj.rate.const_mul u).add (hy.rate.const_mul v)
    simp only [mul_zero, add_zero] at h
    exact h.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring)

private lemma BoundedJet.val_zero (hf : BoundedJet l z f) (hz : Tendsto z l atTop) :
    Tendsto (fun i => (f i).val) l (𝓝 0) := by
  have ht := (Real.tendsto_sqrt_atTop.comp hz).inv_tendsto_atTop
  refine (hf.val.isBoundedUnder_le.smul_tendsto_zero ht).congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
  simp only [smul_eq_mul, Pi.inv_apply, Function.comp_apply]
  field_simp

private lemma SmallJet.val_zero (hf : SmallJet l z f) (hz : Tendsto z l atTop) :
    Tendsto (fun i => (f i).val) l (𝓝 0) :=
  BoundedJet.val_zero ⟨hf.val.isBigO_one ℝ, hf.rate.isBigO_one ℝ⟩ hz

private lemma BoundedJet.attenuate (hf : BoundedJet l z f) (hz : Tendsto z l atTop)
    (ha : Tendsto a l (𝓝 0)) (out : Bool) (m : ℝ) :
    SmallJet l z (fun i => oriented out m (a i) (f i)) := by
  constructor
  · exact (hf.val.isBoundedUnder_le.smul_tendsto_zero ha).congr' (.of_forall fun i => by
      simp only [smul_eq_mul, oriented]
      ring)
  · have he := (hf.val_zero hz).mul (Real.tendsto_sqrt_atTop.comp hz).inv_tendsto_atTop
    have hu := (hf.rate.isBoundedUnder_le.smul_tendsto_zero ha).sub
      ((ha.mul he).const_mul (Crossover.sign out * m))
    simp only [mul_zero, sub_zero] at hu
    exact hu.congr' (.of_forall fun _ => by
      simp only [smul_eq_mul, Pi.inv_apply, Function.comp_apply, oriented]
      ring)

private lemma BoundedJet.val_rate (hf : BoundedJet l z f) (hg : SmallJet l z g)
    (hz : Tendsto z l atTop) :
    Tendsto (fun i => (f i).val * (g i).rate) l (𝓝 0) := by
  refine (hf.val.isBoundedUnder_le.smul_tendsto_zero hg.rate).congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
  simp only [smul_eq_mul]
  field_simp

private lemma BoundedJet.rate_val (hf : BoundedJet l z f) (hg : SmallJet l z g)
    (hz : Tendsto z l atTop) :
    Tendsto (fun i => (f i).rate * (g i).val) l (𝓝 0) := by
  refine (hf.rate.isBoundedUnder_le.smul_tendsto_zero hg.val).congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
  simp only [smul_eq_mul]
  field_simp

variable {U W : ℕ → Jet} {h : ℕ → ℝ}

private lemma crossU_zero (out : Bool) (m : ℝ) (hz : Tendsto z l atTop)
    (hh : Tendsto h l (𝓝 0)) (hf : BoundedJet l z f) (hu : BoundedJet l z U)
    (hw : SmallJet l z W) :
    Tendsto (fun i => crossU out m (h i) (U i) (W i) (f i)) l (𝓝 0) := by
  have hd : Tendsto (fun i => d (h i)) l (𝓝 1) := by
    simpa [d] using ((hh.pow 2).const_add 1).inv₀ (by norm_num)
  have he := ((hf.val_rate hw hz).add ((hf.val_zero hz).mul
    ((((hh.pow 2).const_mul (2*m)).mul hd).mul
      ((hu.val_zero hz).add ((hw.val_zero hz).const_mul (Crossover.sign out)))))).sub
        (hf.rate_val hw hz)
  simp only [zero_mul, add_zero, sub_zero] at he
  refine he.congr' (.of_forall fun _ => ?_)
  unfold crossU offset
  ring

private lemma crossV_zero (m : ℝ) (hz : Tendsto z l atTop)
    (hf : SmallJet l z f) (hu : BoundedJet l z U) (hw : SmallJet l z W) :
    Tendsto (fun i => crossV m (U i) (W i) (f i)) l (𝓝 0) := by
  have he := ((hu.rate_val hf hz).add ((hf.val_zero hz).mul
    ((hw.val_zero hz).const_mul m))).sub (hu.val_rate hf hz)
  simp only [zero_mul, add_zero, sub_zero] at he
  refine he.congr' (.of_forall fun _ => ?_)
  unfold crossV
  ring

private lemma edge_large_vec (out : Bool) (m : ℝ)
    (hz : Tendsto z l atTop) (hh : Tendsto h l (𝓝 0))
    (hj : BoundedJet l z (fun i => (p i).J)) (hy : BoundedJet l z (fun i => (p i).Y))
    (hj' : SmallJet l z (fun i => (q i).J)) (hy' : SmallJet l z (fun i => (q i).Y))
    (c : Coeff) :
    Tendsto (fun i => edge out m (h i) (p i) (q i) c) l (𝓝 c) := by
  have hu := BoundedJet.eval (p := p) hj hy (c 0) (c 1)
  have hw := SmallJet.eval (q := q) hj' hy' (c 2) (c 3)
  have hd : Tendsto (fun i => d (h i)) l (𝓝 1) := by
    simpa [d] using ((hh.pow 2).const_add 1).inv₀ (by norm_num)
  have ht : Tendsto (fun i => th (h i)) l (𝓝 1) := by
    simpa [th] using ((hh.pow 2).const_sub 1).mul hd
  have hD := hd.const_mul (Crossover.sign out * π)
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa only [one_mul, mul_zero, add_zero] using!
      (ht.mul_const (c 0)).add (hD.mul (crossU_zero out m hz hh hy hu hw))
  · simpa only [one_mul, mul_zero, sub_zero] using!
      (ht.mul_const (c 1)).sub (hD.mul (crossU_zero out m hz hh hj hu hw))
  · simpa only [one_mul, mul_zero, sub_zero] using!
      (ht.mul_const (c 2)).sub (hD.mul (crossV_zero m hz hy' hu hw))
  · simpa only [one_mul, mul_zero, add_zero] using!
      (ht.mul_const (c 3)).add (hD.mul (crossV_zero m hz hj' hu hw))

private def attenuated (out : Bool) (m α β : ℝ) (p : Pair) : Pair :=
  ⟨oriented out m α p.J, oriented out m β p.Y⟩

private lemma edge_large {α β : ℕ → ℝ} (hb : Basis m b) (out : Bool)
    (hz : Tendsto z l atTop) (hh : Tendsto h l (𝓝 0))
    (ha : Tendsto α l (𝓝 0)) (hc : Tendsto β l (𝓝 0)) :
    Tendsto (fun i => columns (edge out m (h i) (b (z i)).zero
      (attenuated out m (α i) (β i) (b (z i)).trans))) l (𝓝 1) := by
  have he := edge_large_vec (p := fun i => (b (z i)).zero)
    (q := fun i => attenuated out m (α i) (β i) (b (z i)).trans)
    out m hz hh (bounded_jet hb.scalar.largeJ hz) (bounded_jet hb.scalar.largeY hz)
      ((bounded_jet hb.scalar.largeJm hz).attenuate hz ha out m)
      ((bounded_jet hb.scalar.largeYm hz).attenuate hz hc out m)
  rw [← columns_id]
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (he (basis j)) i

/-- Either unscaled endpoint tends to the identity at large local argument. -/
theorem plain_large (h : Basis m b) (hL : Tendsto L l atTop) (hz : Tendsto z l atTop)
    (out : Bool) :
    Tendsto (fun i => E out m 0 (decay m (L i)) (b (z i))) l (𝓝 1) := by
  have hd := (decay_zero h.pos).comp hL
  refine (edge_large h out hz hd hd hd).congr' ?_
  filter_upwards [hz.eventually (eventually_gt_atTop 0)] with i hi
  exact congrArg columns (funext fun c => (endpoint_edge out m _ (h.scalar.valid _ hi) c).symm)


private lemma phase_large {x : ℝ} (hx : 1 ≤ x) (p : Pair) :
    shift (phaseAt x) p = p := by
  simp [shift, phaseAt, phase, min_eq_left hx]

private lemma normalized_window (m h η : ℝ) (b : Frame) :
    window false m h (rescaled 0 η b).trans =
      attenuated false m (h / η) (h * η) b.trans := by
  simp only [window, rescaled, oriented, attenuated, Pair.mk.injEq, Jet.mk.injEq]
  constructor <;> constructor <;> ring

/-- At the normalized incoming end the two attenuations are h/κ^m=x^(-m)
and hκ^m. In particular κ need not be bounded away from zero. -/
theorem minus_large (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hs : ∀ᶠ i in l, κ i ≤ 1)
    (hx : Tendsto (fun i => zin (κ i) (L i)) l atTop) :
    Tendsto (fun i => minus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l (𝓝 1) := by
  have hd : Tendsto (fun i => decay m (L i)) l (𝓝 0) := (decay_zero h.pos).comp hL
  have ha : Tendsto (fun i => decay m (L i) / (κ i)^m) l (𝓝 0) := by
    refine ((tendsto_rpow_atTop h.pos).comp hx).inv_tendsto_atTop.congr' ?_
    filter_upwards [hk] with i hi
    have hu : 0 < decay m (L i) := Real.exp_pos _
    simp only [Pi.inv_apply, Function.comp_apply]
    rw [zin_pow hi m (L i), div_eq_mul_inv, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hu.ne', one_mul]
  have hc : Tendsto (fun i => decay m (L i) * (κ i)^m) l (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd ?_ ?_
    · filter_upwards [hk] with i hi
      exact (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hi m)).le
    · filter_upwards [hk, hs] with i hi hi'
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.rpow_le_one hi.le hi' h.pos.le)
  refine (edge_large h false hx hd ha hc).congr' ?_
  filter_upwards [hk, hx.eventually (eventually_ge_atTop 1)] with i hi hi'
  have hv := h.scalar.valid _ (zin_pos hi (L i))
  have hr := rescaled_valid hv (phaseAt (zin (κ i) (L i))) (Real.rpow_pos_of_pos hi m).ne'
  apply congrArg columns
  funext c
  rw [conjugate_eq, endpoint_edge _ _ _ hr]
  change _ = edge false m _ (shift _ _) (window false m _
    (rescaled 0 _ _).trans) c
  rw [phase_large hi', normalized_window]

private lemma jump_window (m x : ℝ) (b : ℝ → Frame) :
    inPair m 0 (jAt m b x) (yAt m b x) =
      attenuated false m (x^m)⁻¹ 0 (b x).trans := by
  simp [inPair, jAt, regular, attenuated, oriented, Crossover.sign]
  constructor <;> ring

/-- The limiting incoming transformation also tends to the identity as x→∞. -/
theorem jump_large (h : Basis m b) (hx : Tendsto z l atTop) :
    Tendsto (fun i => jumpAt m b (z i)) l (𝓝 1) := by
  have ha : Tendsto (fun i => ((z i)^m)⁻¹) l (𝓝 0) :=
    ((tendsto_rpow_atTop h.pos).comp hx).inv_tendsto_atTop
  have he : Tendsto (fun _ : ℕ => (0 : ℝ)) l (𝓝 0) := tendsto_const_nhds
  refine (edge_large h false hx he ha he).congr' ?_
  filter_upwards [hx.eventually (eventually_ge_atTop 1)] with i hi
  rw [jumpAt, phase_large hi, ← eq9 _ _ _ (yAt m b (z i)), jump_window]

end Transition.Joint
