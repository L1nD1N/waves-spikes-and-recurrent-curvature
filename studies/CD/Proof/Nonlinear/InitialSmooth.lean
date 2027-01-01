module

public import Nonlinear.Asymptotic
public import Nonlinear.InitialCompact

/-! The transformed fields on the initial group line. The four real
coordinates are the global ratio chart. In this chart the initial twist
is simply minus √3/2 times the second coordinate. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Transition.Tilt Ehlers

def initialFields (x : Bianchi32.Data) (ε ξ : ℝ) : Ehlers.Fields :=
  Ehlers.transfer ε (seedProfile x (seedGroupPoint x 0 ξ))

namespace Initial

abbrev Param := BianchiAttractor.Vec × ℝ

def potential (p : Param) (ξ : ℝ) : ℂ :=
  ⟨Real.exp (-4 * ξ) * (-(Real.sqrt 3 / 2) * p.1 1), Real.exp (-4 * ξ)⟩

def U (p : Param) (ξ : ℝ) : Transition.Tilt.Vec ℝ :=
  Ehlers.spin (Ehlers.phase p.2 (potential p ξ)) (Repeated.vi (stateOf p.1)).U

def z (p : Param) (ξ : ℝ) : ℂ := Ehlers.mobius p.2 (potential p ξ)

def c (p : Param) (_ : ℝ) : ℝ := (Repeated.tilt (Repeated.vi (stateOf p.1))).c

def N (p : Param) (_ : ℝ) : ℝ := (Repeated.vi (stateOf p.1)).N

variable (x : Bianchi32.Data) (ε ξ : ℝ)

theorem seed_potential : seedGroupZ x 0 ξ = potential (x.val, ε) ξ := by
  have hb : stateOf x.val 3 / stateOf x.val 5 = x.val 1 :=
    congrFun (ratios_stateOf x.val) 1
  simp only [seedGroupZ, seedTwist, seedHeight_zero, orbit_zero, mul_one, mul_div_assoc, hb,
    potential]

theorem reading_eq_U : reading x ε 0 = U (x.val, ε) := by
  funext η
  rw [reading_eq, seed_potential x ε]
  simp only [seedBase, seedVI, orbit_zero, Repeated.tilt, U]

theorem fields_z : (fun η => (initialFields x ε η).z) = z (x.val, ε) := by
  funext η
  simp only [initialFields, transfer, seedProfile_group_z, seed_potential x ε, z]

theorem fields_c : (fun η => (initialFields x ε η).c) = c (x.val, ε) := by
  funext η
  simp only [initialFields, transfer_c, seedGroupPoint, seedProfile_point, seedFields_c,
    seedBase, seedVI, orbit_zero, c]

theorem fields_N : (fun η => (initialFields x ε η).N) = N (x.val, ε) := by
  funext η
  simp only [initialFields, transfer_N, seedGroupPoint, seedProfile_point, seedFields_N,
    seedBase, seedVI, orbit_zero, N, Repeated.tilt]

private theorem at_zero : Repeated.Interior (Repeated.vi (stateOf x.val)) := by
  rw [← orbit_zero]
  exact Repeated.interior x.property 0

private theorem current_smooth :
    ContDiffAt ℝ ⊤ (fun y => (Repeated.vi (stateOf y)).U) x.val := by
  have h := stateOf_smooth
  refine contDiffAt_pi.mpr fun i => ?_
  refine ContDiffAt.div ?_ ?_ (at_zero x).delta.ne'
  · fin_cases i <;> simp [VI.num, Repeated.vi] <;> fun_prop
  · simp only [VI.delta, Repeated.vi]
    fun_prop

theorem c_smooth : ContDiffAt ℝ ⊤ (Function.uncurry c) ((x.val, ε), ξ) := by
  have h := stateOf_smooth
  simp only [Function.uncurry_def, c, Repeated.tilt]
  refine ContDiffAt.div ?_ ?_ (at_zero x).d.ne' <;> simp only [Repeated.vi] <;> fun_prop

theorem N_smooth : ContDiffAt ℝ ⊤ (Function.uncurry N) ((x.val, ε), ξ) := by
  have h := stateOf_smooth
  simp only [Function.uncurry_def, N, VI.N]
  refine ContDiffAt.div ?_ ?_ (at_zero x).delta.ne' <;>
    simp only [VI.delta, Repeated.vi] <;> fun_prop

private theorem potential_smooth : ContDiff ℝ ⊤ (Function.uncurry potential) := by
  have h : ContDiff ℝ ⊤ Complex.ofReal := Complex.ofRealCLM.contDiff
  simp only [Function.uncurry_def, potential, Complex.mk_eq_add_mul_I]
  fun_prop

private theorem denominator_smooth :
    ContDiff ℝ ⊤ (fun v : Param × ℝ => Ehlers.den v.1.2 (potential v.1 v.2)) :=
  contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst.snd).mul potential_smooth)

private theorem inv_smooth :
    ContDiff ℝ ⊤ (fun v : Param × ℝ => (Ehlers.den v.1.2 (potential v.1 v.2))⁻¹) :=
  denominator_smooth.inv fun v => den_ne _ (z := potential v.1 v.2) (Real.exp_pos _)

theorem z_smooth : ContDiff ℝ ⊤ (Function.uncurry z) := by
  simp only [Function.uncurry_def, z, mobius, div_eq_mul_inv]
  exact potential_smooth.mul inv_smooth

private theorem phase_smooth :
    ContDiff ℝ ⊤ (fun v : Param × ℝ => Ehlers.phase v.1.2 (potential v.1 v.2)) := by
  simp only [phase, div_eq_mul_inv]
  exact (Complex.conjCLE.contDiff.comp denominator_smooth).mul inv_smooth

private theorem spin_smooth :
    ContDiff ℝ ⊤ (Function.uncurry Ehlers.spin) := by
  refine contDiff_pi.mpr fun i => ?_
  have hr : ContDiff ℝ ⊤ Complex.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ⊤ Complex.im := Complex.imCLM.contDiff
  fin_cases i <;> simp [Function.uncurry_def, Ehlers.spin, Ehlers.V, Ehlers.T] <;> fun_prop

theorem U_smooth : ContDiffAt ℝ ⊤ (Function.uncurry U) ((x.val, ε), ξ) := by
  have hc : ContDiffAt ℝ ⊤ (fun p : Param × ℝ => (Repeated.vi (stateOf p.1.1)).U)
      ((x.val, ε), ξ) := by
    exact ContDiffAt.comp ((x.val, ε), ξ) (f := fun p : Param × ℝ => p.1.1)
      (current_smooth x) contDiffAt_fst.fst
  exact spin_smooth.contDiffAt.comp ((x.val, ε), ξ) (phase_smooth.contDiffAt.prodMk hc)

end Initial
end Nonlinear
