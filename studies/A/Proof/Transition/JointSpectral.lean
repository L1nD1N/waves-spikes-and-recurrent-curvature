module
public import Transition.JointZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter Set
open scoped Matrix Real Topology

variable {m : ℝ} {b : ℝ → Frame} {κ L : ℕ → ℝ} {l : Filter ℕ}

theorem outAt_zero (m : ℝ) : outAt m 0 = 1 := by
  rw [← columns_id]
  unfold outAt
  congr 1
  ext c i
  fin_cases i <;> simp [outgoing,shear]

theorem kasner_limit {a : ℝ} (m : ℝ)
    (ha : Tendsto (fun i => ((κ i)^m)⁻¹) l (𝓝 a)) :
    Tendsto (fun i => columns (kasner m (κ i))) l (𝓝 (outAt m a)) := by
  have hc : Continuous (outAt m) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> simp [outAt,columns,outgoing,shear] <;> fun_prop
  refine ((hc.tendsto a).comp ha).congr (fun i => ?_)
  simp only [Function.comp_apply,kasner_eq,div_eq_mul_inv,outAt,outgoing]

theorem high_power (hm : 0 < m) (hL : Tendsto L l atTop)
    {c : ℝ} (hc : 0 < c) (hy : ∀ᶠ i in l, c ≤ zout (κ i) (L i)) :
    Tendsto (fun i => ((κ i)^m)⁻¹) l (𝓝 0) := by
  have ht : Tendsto κ l atTop := by
    have H := (Real.tendsto_exp_atTop.comp hL).const_mul_atTop hc
    refine tendsto_atTop_mono' l ?_ H
    filter_upwards [hy] with n hn
    simp only [Function.comp_apply]
    rwa [zout,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hn
  exact (tendsto_rpow_atTop hm |>.comp ht).inv_tendsto_atTop

theorem raw_error {a : ℝ} (hm : 0 < m) (hs : ∀ᶠ i in l, 1 ≤ κ i)
    (ha : Tendsto (fun i => ((κ i)^m)⁻¹) l (𝓝 a))
    (hi : Tendsto (fun i => E false m 0 (decay m (L i)) (b (zin (κ i) (L i)))) l (𝓝 1))
    (ho : Tendsto (fun i => E true m 0 (decay m (L i)) (b (zout (κ i) (L i)))) l
      (𝓝 (outAt m a))) :
    Tendsto (fun i => error m b (κ i) (L i)) l (𝓝 0) := by
  have hh := (ho.mul (inverse_limit isUnit_one hi)).sub (kasner_limit m ha)
  rw [inv_one,mul_one,sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [hs] with i hi
  rw [error, min_eq_left (Real.one_le_rpow hi hm.le), one_pow, one_smul]
  rfl

theorem scale_limit {A : Mat} (hu : IsUnit A)
    (hi : Tendsto (fun i => minus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l (𝓝 A))
    (ho : Tendsto (fun i => plus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l
      (𝓝 (outAt m 1))) :
    Tendsto (fun i => scaledAt m b (κ i) (L i)) l (𝓝 (outAt m 1 * A⁻¹)) :=
  ho.mul (inverse_limit hu hi)

theorem lossless_low {A : Mat} (hu : IsUnit A)
    (hi : Tendsto (fun i => minus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l (𝓝 A))
    (ho : Tendsto (fun i => plus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l
      (𝓝 (outAt m 1)))
    (hj : Tendsto (fun i => jumpAt m b (zin (κ i) (L i))) l (𝓝 A)) :
    Tendsto (fun i => scaledAt m b (κ i) (L i) - law m b (zin (κ i) (L i))) l (𝓝 0) := by
  have hh := (scale_limit hu hi ho).sub ((inverse_limit hu hj).const_mul (outAt m 1))
  rw [sub_self] at hh
  exact hh

end Transition.Joint
