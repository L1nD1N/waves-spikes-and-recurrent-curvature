module
public import Transition.WeylLimits
public import Transition.WeylDerivatives
public import Transition.Measured
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl
open Real Filter
open scoped Topology

/-! # Two raw curvature contrasts for one transverse Taub solution

The frequency is exp(-L)/2. The observations at -L and L have the same
nonzero curvature variable. The two contrasts are computed on the same
wall solution with the same curvature clock. -/

def frequency (L : ℝ) := exp (-L) / 2
def parameter (L : ℝ) := exp (-(L/2))

def measured (s : Degree) (κ t : ℝ) : ℝ :=
  amplitude s (3/2) (Wall.taubT (3/2) t) (Wall.taubS (3/2) t)
    (Wall.waveNumber κ t) (Wave.data κ t)

def Regular (T S : ℝ) : Prop :=
  let a := speed (3/2) T
  let q := (3/2*S)^2
  0 < F a q ∧ 0 < clockRate a q (3/2) T

def RegularAt (t : ℝ) : Prop := Regular (Wall.taubT (3/2) t) (Wall.taubS (3/2) t)

theorem measured_eq (s : Degree) (κ t : ℝ) :
    measured s κ t = transverse s (Wall.taubT (3/2) t) (Wall.taubS (3/2) t)
      (Wall.waveNumber κ t) := rfl

theorem data_solves {κ : ℝ} (hk : 0 < κ) (t : ℝ) :
    Wall.WallAt (3/2) (Wall.taubT (3/2)) (Wall.taubS (3/2))
      (Wall.waveNumber κ) (Wave.data κ) t :=
  Wall.toWall_deriv (Wall.taub_profile _ hk.ne' t) (Wave.seed_solves hk t)

/-- The nonconstant lapse coefficient is fixed by the momentum equation.
For a pure transverse seed it is exactly minus twice the longitudinal field. -/
theorem transverse_lapse (m T S V Vd : ℝ) {z : ℝ} (hz : z ≠ 0) :
    let y := Wall.toWall m T S z ![0,0,V,Vd]
    (-2 * speed m T * y 0 + 2 * (m*S) * y 3 / z) = -2*y 0 := by
  simp only [Wall.toWall_eq,Wall.beta,Matrix.cons_val_zero,Matrix.cons_val,speed]
  field_simp
  ring

/-- Apply the exact projection to unscaled diagonal traces. The lapse
variation on the right is given by the momentum constraint. -/
theorem measured_projection (s : Degree) {κ : ℝ} (hk : 0 < κ) (t : ℝ) :
    let m := (3/2:ℝ)
    let T := Wall.taubT m t
    let h := m * Wall.taubS m t
    let a := speed m T
    let z := Wall.waveNumber κ t
    let y := Wave.data κ t
    let E := electric a (h^2)
    let B := h • magnetic a (h^2)
    let Et := de a (h^2) (-(h^2)) (-m*T) 0
    let Bt := h • dm a (h^2) (-(h^2)) (-m*T) 0
    let H := (h*y 0 + z*y 2)/h
    let u := de a (h^2) (y 1) H (z^2*y 0)
    let v := h • dm a (h^2) (y 1) H (z*y 3/h)
    measured s κ t =
      project (clock E B Et Bt (-(3+a^2+h^2))) (first s E B Et Bt)
        (clock E B u v (-2*a*y 0 + 2*h*y 3/z)) (first s E B u v) := by
  intro m T h a z y E B Et Bt H u v
  have he : -2*a*y 0 + 2*h*y 3/z = -2*y 0 :=
    transverse_lapse m T (Wall.taubS m t) (Crest.V z) (Crest.Vdot z)
      (Wall.waveNumber_pos hk t).ne'
  rw [he]
  exact (contrast_profile s a h m T (y 1) H (z^2*y 0) (z*y 3/h) (y 0)).symm

theorem regular_near {T S : ℝ → ℝ} (ht : ContinuousAt T 0) (hs : ContinuousAt S 0)
    (hu : S 0 = 0) (h₁ : speed (3/2) (T 0) - 1 ≠ 0)
    (h₂ : speed (3/2) (T 0) + 1 ≠ 0) :
    ∀ᶠ u in 𝓝 (0:ℝ), Regular (T u) (S u) := by
  let a := fun u => speed (3/2) (T u)
  let q := fun u => (3/2*S u)^2
  have ha : ContinuousAt a 0 := by unfold a speed; fun_prop
  have hq : ContinuousAt q 0 := by unfold q; fun_prop
  have hq0 : q 0 = 0 := by simp [q,hu]
  have hf : 0 < F (a 0) (q 0) := by rw [hq0]; exact F_pos h₁ h₂
  have hn := hf.ne'
  have hc : ContinuousAt (fun u => clockRate (a u) (q u) (3/2) (T u)) 0 := by
    unfold clockRate
    fun_prop (disch := assumption)
  have hc0 : 0 < clockRate (a 0) (q 0) (3/2) (T 0) := by
    rw [hq0,clockRate_zero]
    exact base_pos _
  exact ((continuousAt_F ha hq).eventually (lt_mem_nhds hf)).and
    (hc.eventually (lt_mem_nhds hc0))

theorem regular_cuts :
    ∀ᶠ u in 𝓝 (0:ℝ), Regular (-cutT u) (cutS u) ∧ Regular (cutT u) (cutS u) := by
  have ht : ContinuousAt cutT 0 := by unfold cutT; fun_prop (disch := norm_num)
  have hs : ContinuousAt cutS 0 := by unfold cutS; fun_prop (disch := norm_num)
  have hu : cutS 0 = 0 := by norm_num [cutS]
  exact (regular_near ht.neg hs hu (by norm_num [speed,cutT]) (by norm_num [speed,cutT])).and
    (regular_near ht hs hu (by norm_num [speed,cutT]) (by norm_num [speed,cutT]))

theorem parameter_pos (L : ℝ) : 0 < parameter L := exp_pos _

theorem parameter_limit : Tendsto parameter atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall parameter_pos⟩
  have h : Tendsto (fun L : ℝ => L/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  exact tendsto_exp_neg_atTop_nhds_zero.comp h

private theorem exp_wall (L : ℝ) :
    exp (-(3/2*L)) = parameter L ^ 3 ∧ exp (3/2*L) = (parameter L ^ 3)⁻¹ := by
  have h : exp (-(3/2*L)) = parameter L ^ 3 := by
    unfold parameter
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  exact ⟨h,by rw [← h,exp_neg, inv_inv]⟩

theorem time_T (L : ℝ) : Wall.taubT (3/2) L = cutT (parameter L) := by
  have := parameter_pos L
  rw [Wall.taubT,tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,
      (exp_wall L).1,(exp_wall L).2,cutT]
  field_simp

theorem time_S (L : ℝ) : Wall.taubS (3/2) L = cutS (parameter L) := by
  have := parameter_pos L
  rw [Wall.taubS,cosh_eq,(exp_wall L).1,(exp_wall L).2,cutS]
  field_simp

theorem time_T_neg (L : ℝ) : Wall.taubT (3/2) (-L) = -cutT (parameter L) := by
  rw [Wall.taubT,mul_neg,tanh_neg,← time_T]
  rfl

theorem time_S_neg (L : ℝ) : Wall.taubS (3/2) (-L) = cutS (parameter L) := by
  rw [Wall.taubS,mul_neg,cosh_neg,← time_S]
  rfl

theorem input_frequency (L : ℝ) : Wall.waveNumber (frequency L) (-L) = 1/2 := by
  rw [Wall.waveNumber,frequency,neg_neg,exp_neg]
  field_simp

theorem output_frequency (L : ℝ) :
    Wall.waveNumber (frequency L) L = cutZ (parameter L) := by
  rw [Wall.waveNumber,frequency,cutZ,parameter,← exp_nat_mul,
    div_mul_eq_mul_div,← exp_add]
  congr 2
  norm_num
  ring

theorem input_eq (s : Degree) (L : ℝ) :
    measured s (frequency L) (-L) = entry s (parameter L) := by
  rw [measured_eq,time_T_neg,time_S_neg,input_frequency,entry]

theorem output_eq (s : Degree) (L : ℝ) :
    measured s (frequency L) L = exit s (parameter L) := by
  rw [measured_eq,time_T,time_S,output_frequency,exit]

theorem measured_limit (s : Degree) :
    Tendsto (fun L => measured s (frequency L) L / measured s (frequency L) (-L))
      atTop (𝓝 (raw s)) := by
  simp_rw [input_eq,output_eq]
  exact (gain_limit s).comp parameter_limit

/-- The nonzero frequency is constant along each solution. For sufficiently
large symmetric windows the curvature clock is regular at both observations.
The absolute quadratic contrast decreases and the absolute cubic contrast
increases by a factor exceeding eight. -/
theorem one_pass :
    ∀ᶠ L in atTop, 0 < frequency L ∧
      (∀ t, Wall.WallAt (3/2) (Wall.taubT (3/2)) (Wall.taubS (3/2))
        (Wall.waveNumber (frequency L)) (Wave.data (frequency L)) t) ∧
      RegularAt (-L) ∧ RegularAt L ∧
      |measured .quad (frequency L) L| < |measured .quad (frequency L) (-L)| ∧
      8 * |measured .cube (frequency L) (-L)| < |measured .cube (frequency L) L| := by
  have hr := (tendsto_nhdsWithin_iff.mp parameter_limit).1.eventually regular_cuts
  filter_upwards [hr,parameter_limit.eventually eventually_raw_gains] with L hh hg
  have hk : 0 < frequency L := by unfold frequency; positivity
  refine ⟨hk,data_solves hk,?_,?_,?_⟩
  · rw [RegularAt,time_T_neg,time_S_neg]
    exact hh.1
  · rw [RegularAt,time_T,time_S]
    exact hh.2
  · simp_rw [input_eq,output_eq]
    exact hg

end Transition.Weyl

