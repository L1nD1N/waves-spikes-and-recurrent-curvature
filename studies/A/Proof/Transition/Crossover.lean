module
public import Transition.CrossoverMatrix

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! A joint low-x limit with explicit scalar assumptions Near.
The left and right cut lengths tend to infinity, x = κ exp L tends
to zero, and (L+R) exp(-m R) tends to zero. This last condition is
automatic when L = O(R). No matrix error estimate is assumed. -/

variable {α : Type*} {l : Filter α} {κ L R : α → ℝ}
  {m C k B : ℝ} {b : ℝ → Frame}

structure Windows (l : Filter α) (m : ℝ) (κ L R : α → ℝ) : Prop where
  positive : ∀ᶠ t in l, 0 < κ t
  left : Tendsto L l atTop
  right : Tendsto R l atTop
  horizon : Tendsto (fun t => zin (κ t) (L t)) l (𝓝[>] 0)
  tail : Tendsto (fun t => (L t+R t)*decay m (R t)) l (𝓝 0)

theorem windows_of_le (hm : 0 < m) (hk : ∀ᶠ t in l, 0 < κ t)
    (hL : Tendsto L l atTop) (hR : Tendsto R l atTop)
    (hx : Tendsto (fun t => zin (κ t) (L t)) l (𝓝[>] 0))
    {A : ℝ} (hA : 0 ≤ A) (hle : ∀ᶠ t in l, L t ≤ A*R t) :
    Windows l m κ L R := by
  refine ⟨hk,hL,hR,hx,?_⟩
  have hd : Tendsto (fun t => (1+R t)*decay m (R t)) l (𝓝 0) :=
    (show Tendsto _ _ _ from decay_fast hm).comp hR
  have hh := hd.const_mul (A+1)
  rw [mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hL.eventually (eventually_ge_atTop 0),
    hR.eventually (eventually_ge_atTop 0),hle] with t h₁ h₂ h₃
  have hp : 0 < decay m (R t) := Real.exp_pos _
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hp.le

lemma Windows.outgoing (hw : Windows l m κ L R) :
    Tendsto (fun t => zout (κ t) (R t)) l (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,hw.positive.mono fun t ht => zout_pos ht _⟩
  have he := zero_mul_limit (tendsto_nhdsWithin_iff.mp hw.horizon).1
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hw.left.atTop_add_atTop hw.right))
  refine he.congr' (.of_forall fun t => ?_)
  simp only [Function.comp_apply,zin,zout,mul_assoc,←Real.exp_add]
  ring_nf

lemma Windows.log_difference (hw : Windows l m κ L R) :
    ∀ᶠ t in l, L t+R t = Real.log (zin (κ t) (L t)) - Real.log (zout (κ t) (R t)) := by
  filter_upwards [hw.positive] with t ht
  simp only [zin,zout,Real.log_mul ht.ne' (Real.exp_pos _).ne',Real.log_exp]
  ring

lemma Windows.log_bound (hw : Windows l m κ L R) :
    ∀ᶠ t in l, 0 ≤ L t+R t ∧ L t+R t ≤ -Real.log (zout (κ t) (R t)) := by
  have h₁ := (tendsto_nhdsWithin_iff.mp hw.horizon).1
  filter_upwards [hw.positive,hw.log_difference,hw.left.eventually (eventually_ge_atTop 0),
    hw.right.eventually (eventually_ge_atTop 0),h₁.eventually (gt_mem_nhds zero_lt_one)]
    with t ht hd hL hR hx
  refine ⟨add_nonneg hL hR,?_⟩
  rw [hd]
  have hx' : Real.log (zin (κ t) (L t)) ≤ 0 := Real.log_nonpos (zin_pos ht _).le (le_of_lt hx)
  linarith

theorem minus_limit (hm : 0 < m) (hb : Near m C k B b) (hw : Windows l m κ L R) :
    Tendsto (fun t => minus m (κ t) (phase k (zin (κ t) (L t))) (L t) b) l
      (𝓝 (columns (jump (star m C) 0 (π*m*(star m C)^2)))) := by
  have he := edge_matrix_limit false m (hb.incoming hw.horizon ((decay_zero hm).comp hw.left))
  rw [reduced_in] at he
  refine he.congr' ?_
  filter_upwards [hw.positive] with t ht
  exact (minus_edge m k (L t) ht (hb.valid _ (zin_pos ht _))).symm

theorem plus_limit (hm : 0 < m) (hb : Near m C k B b) (hw : Windows l m κ L R) :
    Tendsto (fun t => plus m (κ t) (phase k (zin (κ t) (L t))) (R t) b) l
      (𝓝 (columns (outgoing m C))) := by
  have he := edge_matrix_limit true m (hb.outgoing hw.outgoing ((decay_zero hm).comp hw.right)
    hw.log_difference hw.log_bound hw.tail)
  rw [reduced_out] at he
  refine he.congr' ?_
  filter_upwards [hw.positive] with t ht
  exact (plus_edge m _ (R t) ht (hb.valid _ (zout_pos ht _))).symm

/-- Full normalized two-ended matrix limit for the low-x regime. -/
theorem low_x_matrix (hm : 0 < m) (hC : C ≠ 0) (hb : Near m C k B b)
    (hw : Windows l m κ L R) :
    Tendsto (fun t => scaled m (κ t) (phase k (zin (κ t) (L t))) (L t) (R t) b) l
      (𝓝 (columns (low m C))) := by
  let A := columns (jump (star m C) 0 (π*m*(star m C)^2))
  have hu : IsUnit A := columns_unit (jump_form _ _ _)
  have hi : ContinuousAt Inv.inv A := by
    refine continuousAt_matrix_inv A ?_
    rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det A).mp hu).ne_zero
  rw [←low_matrix hm.ne' hC]
  exact (plus_limit hm hb hw).mul (hi.tendsto.comp (minus_limit hm hb hw))

/-- Equation (11) for the actual scattering operator conjugated by
the common coordinate change at the two cuts. The output applies to
every fixed vector in those scaled coordinates. -/
theorem low_x_transfer (hm : 0 < m) (hC : C ≠ 0) (hb : Near m C k B b)
    (hw : Windows l m κ L R) (c : Coeff) :
    Tendsto (fun t =>
      let ℓ := phase k (zin (κ t) (L t))
      let η := (κ t)^m
      Shear.normalize ℓ η (scattering m (κ t) 0 b (L t) (R t) *ᵥ restore ℓ η c)) l
      (𝓝 (low m C c)) := by
  have hc : Continuous (fun A : Mat => A *ᵥ c) :=
    continuous_id.matrix_mulVec continuous_const
  rw [←columns_mulVec (low_form hm.ne' hC)]
  refine ((hc.tendsto _).comp (low_x_matrix hm hC hb hw)).congr' ?_
  filter_upwards [hw.positive] with t ht
  exact scaled_apply m _ _ _ ht (hb.valid _ (zin_pos ht _)) (hb.valid _ (zout_pos ht _)) c

end Transition.Crossover
