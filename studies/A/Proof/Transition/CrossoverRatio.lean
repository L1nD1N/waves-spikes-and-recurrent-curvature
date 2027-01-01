module
public import Transition.CrossoverAffine
import Mathlib.Analysis.Calculus.LHopital

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter Set Wall
open scoped Matrix Real Topology

/-! Recovering the decaying transverse mode from the growing one.
The ratio J/Y tends to zero. Dividing by exp(-2mt) and applying
l'Hôpital's rule exposes the Wronskian normalization of j. -/

variable {m C : ℝ} {p : ℝ → Pair}

lemma decay_deriv (m t : ℝ) :
    HasDerivAt (decay m) (-m * decay m t) t := by
  convert! (((hasDerivAt_id' t).const_mul m).neg.exp) using 1
  simp [decay,mul_comm]

lemma ratio_limit (hm : 0 < m) (hC : C ≠ 0)
    (hj : Trans m (fun t => (p t).J) 0) (hy : Trans m (fun t => (p t).Y) (-C))
    (dj : ∀ t, HasDerivAt (fun u => (p u).J.val) (p t).J.rate t)
    (dy : ∀ t, HasDerivAt (fun u => (p u).Y.val) (p t).Y.rate t)
    (hp : ∀ t, (p t).valid) :
    Tendsto (fun t => (p t).J.val / (p t).Y.val / decay m t^2) atTop
      (𝓝 (wr/(2*m*(-C)^2))) := by
  have hn := hy.val.eventually_ne (neg_ne_zero.mpr hC)
  obtain ⟨s,hs⟩ := eventually_atTop.mp hn
  have hY (t : ℝ) (ht : s ≤ t) := right_ne_zero_of_mul (hs t ht : decay m t * (p t).Y.val ≠ 0)
  have he : Tendsto (fun t => (p t).J.val / (p t).Y.val) atTop (𝓝 0) := by
    have hu := hj.val.div hy.val (neg_ne_zero.mpr hC)
    rw [zero_div] at hu
    refine hu.congr' (.of_forall fun t => ?_)
    exact mul_div_mul_left _ _ (Real.exp_pos _).ne'
  apply HasDerivAt.lhopital_zero_atTop_on_Ioi (a := s)
    (f' := fun t => -wr/(p t).Y.val^2)
    (g' := fun t => -2*m*decay m t^2) _ _ _ he (square_zero (decay_zero hm))
  · have hh := (tendsto_const_nhds (x := wr)).div
      ((hy.val.pow 2).const_mul (2*m)) (mul_ne_zero (by positivity) (pow_ne_zero _ (neg_ne_zero.mpr hC)))
    refine hh.congr' (.of_forall fun t => ?_)
    have hd : 0 < decay m t := Real.exp_pos _
    simp only [Pi.div_apply,X,mul_pow,div_eq_mul_inv]
    field_simp
  · intro t ht
    convert! (dj t).div (dy t) (hY t ht.le) using 1
    rw [←show bracket (p t).J (p t).Y = wr from hp t]
    unfold bracket
    ring
  · intro t _
    convert! (decay_deriv m t).pow 2 using 1
    ring
  · intro t _
    unfold decay
    positivity

theorem regular_limit (hm : 0 < m) (hC : C ≠ 0)
    (hj : Trans m (fun t => (p t).J) 0) (hy : Trans m (fun t => (p t).Y) (-C))
    (dj : ∀ t, HasDerivAt (fun u => (p u).J.val) (p t).J.rate t)
    (dy : ∀ t, HasDerivAt (fun u => (p u).Y.val) (p t).Y.rate t)
    (hp : ∀ t, (p t).valid) :
    Tendsto (fun t => (regular m (decay m t) (p t)).val) atTop (𝓝 (star m C)) ∧
    Tendsto (fun t => (regular m (decay m t) (p t)).rate) atTop (𝓝 0) := by
  have hn := hy.val.eventually_ne (neg_ne_zero.mpr hC)
  have hπ := Real.pi_pos
  have hJ : Tendsto (fun t => (regular m (decay m t) (p t)).val) atTop (𝓝 (star m C)) := by
    have ht := (ratio_limit hm hC hj hy dj dy hp).mul hy.val
    rw [show wr/(2*m*(-C)^2)*(-C) = star m C by unfold star wr; field_simp] at ht
    refine ht.congr' ?_
    filter_upwards [hn] with t ht
    have hd : 0 < decay m t := Real.exp_pos _
    have hY := right_ne_zero_of_mul (ht : decay m t * (p t).Y.val ≠ 0)
    simp only [regular,X]
    field_simp
  refine ⟨hJ,?_⟩
  have he := ((hJ.mul (hy.rate.zero.add (hy.val.const_mul (2*m)))).sub_const wr).div
    hy.val (neg_ne_zero.mpr hC)
  rw [show (star m C * (0+2*m*(-C))-wr)/(-C) = 0 by unfold star wr; field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [hn] with t ht
  have hd : 0 < decay m t := Real.exp_pos _
  have hY := right_ne_zero_of_mul (ht : decay m t * (p t).Y.val ≠ 0)
  rw [←show bracket (p t).J (p t).Y = wr from hp t]
  simp only [regular,Xdot,X,bracket,Pi.div_apply]
  field_simp
  ring

end Transition.Crossover
