module
public import Transition.PassageUniform
import Transition.JointZero
import Transition.JointWeight

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Crossover Filter
open scoped Matrix Real Topology

/-! The third column in the unscaled free comparison.
The input contributes one factor η. It cancels the 1/η on the
third output, leaving a polynomial in η and the weighted shift. -/

def thirdOutput (η r : ℝ) (v : Vec ℂ) : Vec ℂ :=
  ![η*v 0-r*v 1,η*v 1,v 2,(η:ℂ)^2*v 3]

private lemma enter_third (m k ℓ : ℝ) {η : ℝ} (hη : η ≠ 0) (a : Base ℝ) (b : Frame) :
    enter m k a b (basis 2) = (η:ℂ) • enter m k a (rescaled ℓ η b) (basis 2) := by
  have hn := Complex.ofReal_ne_zero.mpr hη
  rw [enter,enter,←map_smul]
  apply congrArg Uniform.pack
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;>
      simp [Base.fromCoords,Base.yNumerator,embed,free,expand,Pair.eval,basis,rescaled] <;>
      field_simp
  · simp [Base.fromCoords,embed,free,expand,Pair.eval,basis,rescaled]
    field_simp
  · simp [Base.fromCoords,embed,free,expand,Pair.eval,basis,rescaled]

private lemma leave_third (m k ℓ : ℝ) {η : ℝ} (hη : η ≠ 0) (a : Base ℝ) (b : Frame)
    (v : Uniform.Space) :
    leave false m k a b ((η:ℂ) • v) =
      thirdOutput η (η*ℓ) (leave false m k a (rescaled ℓ η b) v) := by
  have hn := Complex.ofReal_ne_zero.mpr hη
  have hc : a.toComplex.coords (retrieve false a k ((η:ℂ) • v)) =
      (η:ℂ) • a.toComplex.coords (retrieve false a k v) := by
    simp only [retrieve,Bool.false_eq_true,ite_false,map_smul]
    funext i
    fin_cases i <;> simp [Base.coords] <;> ring
  rw [leave,hc,leave]
  generalize a.toComplex.coords (retrieve false a k v) = y
  funext i
  fin_cases i <;> simp [coefficients,thirdOutput,rescaled,shift] <;> field_simp
  ring

variable {m : ℝ} {b : ℝ → Frame}

theorem third_apply (m : ℝ) {k : ℝ} (hk : 0 < k) (t : ℝ)
    (b : ℝ → Frame) (a d : Base ℝ) (P : Uniform.Op) :
    send false m k a d (b (zin k t)) (b (zout k t)) P (basis 2) =
      thirdOutput (k^m) (k^m*Joint.phaseAt (zin k t))
        (scaledTransfer m k t b a d P (basis 2)) := by
  have hn := (Real.rpow_pos_of_pos hk m).ne'
  let ℓ := Joint.phaseAt (zin k t)
  rw [send,enter_third m k ℓ hn,map_smul,leave_third m k ℓ hn]
  rfl

variable {L κ : ℕ → ℝ} {a d : ℕ → Base ℝ} {P : ℕ → Uniform.Op}

lemma thirdOutput_zero {η u : ℕ → ℝ} {v : ℕ → Vec ℂ} {c : Vec ℂ}
    (hη : Tendsto η atTop (𝓝 0)) (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 c)) (hc : c 2 = 0) :
    Tendsto (fun n => thirdOutput (η n) (u n) (v n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n => (η n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using hη.ofReal
  have hr : Tendsto (fun n => (u n : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using hu.ofReal
  have hh := tendsto_pi_nhds.mp hv
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · simpa only [zero_mul,sub_zero] using! (he.mul (hh 0)).sub (hr.mul (hh 1))
  · simpa only [zero_mul] using! he.mul (hh 1)
  · simpa only [hc] using! hh 2
  · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using! (he.pow 2).mul (hh 3)

theorem third_small (hb : Joint.Basis m b) (hL : Tendsto L atTop atTop)
    (hk : ∀ n, 0 < κ n) (hx : Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0))
    {c : Vec ℂ} (hv : Tendsto (fun n => scaledTransfer m (κ n) (L n) b
      (a n) (d n) (P n) (basis 2)) atTop (𝓝 c)) (hc : c 2 = 0) :
    Tendsto (fun n => send false m (κ n) (a n) (d n)
      (b (zin (κ n) (L n))) (b (zout (κ n) (L n))) (P n) (basis 2)) atTop (𝓝 0) := by
  have hz : Tendsto κ atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => (hk i).le) ?_ (tendsto_nhdsWithin_iff.mp hx).1
    filter_upwards [hL.eventually (eventually_ge_atTop 0)] with i hi
    exact le_mul_of_one_le_right (hk i).le (Real.one_le_exp hi)
  have hη : Tendsto (fun n => κ n ^ m) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hb.pos.ne'] using hz.rpow_const (p := m) (Or.inr hb.pos.le)
  have hr := Joint.phase_small hb.pos hL (.of_forall hk) (hz.eventually_le_const zero_lt_one) hz
  exact (thirdOutput_zero hη hr hv hc).congr
    (fun n => (third_apply m (hk n) (L n) b (a n) (d n) (P n)).symm)

/-- The unscaled third column vanishes, and its error relative to the
fixed-frequency Kasner comparison converges to minus the unit column.
Only the scaled third-column hypothesis is required. -/
theorem third_column (hb : Joint.Basis m b) (hL : Tendsto L atTop atTop)
    (hk : ∀ n, 0 < κ n) (hx : Tendsto (fun n => zin (κ n) (L n)) atTop (𝓝[>] 0))
    (he : ∀ i : Fin 4, Tendsto (fun n => scaledTransfer m (κ n) (L n) b
      (a n) (d n) (P n) (basis 2) i - (Joint.law m b (zin (κ n) (L n)) i 2 : ℂ))
        atTop (𝓝 0)) :
    Tendsto (fun n => send false m (κ n) (a n) (d n)
      (b (zin (κ n) (L n))) (b (zout (κ n) (L n))) (P n) (basis 2)) atTop (𝓝 0) ∧
    Tendsto (fun n => send false m (κ n) (a n) (d n)
      (b (zin (κ n) (L n))) (b (zout (κ n) (L n))) (P n) (basis 2)
      - colored (columns (kasner m (κ n)) *ᵥ basis 2)) atTop (𝓝 (-colored (basis 2))) := by
  let M := columns (low m (leading m))
  have hm : Tendsto (fun n => Joint.law m b (zin (κ n) (L n))) atTop (𝓝 M) := by
    have hu := (Joint.inverse_limit (Joint.isUnit_jumpZero m) (Joint.jump_zero hb hx)).const_mul
      (Joint.outAt m 1)
    rw [Joint.outAt, mul_one, Joint.jumpZero,
      low_matrix hb.pos.ne' (Normalization.leading_positive hb.pos).ne'] at hu
    simpa only [Joint.law,Joint.outAt,mul_one,M] using hu
  have hv : Tendsto (fun n => scaledTransfer m (κ n) (L n) b (a n) (d n) (P n) (basis 2))
      atTop (𝓝 (fun i => (M i 2 : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hi := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hm i) 2).ofReal
    simpa only [sub_add_cancel,zero_add] using (he i).add hi
  have ht := third_small hb hL hk hx hv (by simp [M,columns,low,basis])
  refine ⟨ht,?_⟩
  simpa only [Joint.kasner_third,zero_sub] using ht.sub_const (colored (basis 2))

/-- Consequently the unweighted error norm tends to one.
The statement gives no equivalent on the smaller η² scale. -/
theorem third_error_norm {v : ℕ → Vec ℂ}
    (hv : Tendsto v atTop (𝓝 (-colored (basis 2)))) :
    Tendsto (fun n => ‖v n‖) atTop (𝓝 1) := by
  have he : colored (basis 2) = Pi.single (2 : Fin 4) (1 : ℂ) := by
    funext i
    fin_cases i <;> simp [colored,basis]
  simpa only [norm_neg,he,Pi.norm_single,norm_one] using hv.norm

end Transition.Passage
