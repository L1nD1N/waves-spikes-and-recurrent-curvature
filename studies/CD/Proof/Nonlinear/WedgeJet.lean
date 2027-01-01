module
public import Nonlinear.WedgeValues
public import Nonlinear.Asymptotic
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open BianchiZero BianchiAttractor Transition.Curved Transition.Tilt Filter
open scoped Topology

/-! A chart for the curvature jet and its derivatives at both endpoints.
The last two coordinates are α = √3 b/(2a) and p = εΛ. They are kept
independent to take derivatives across the limiting face a = 0. -/

abbrev Node := State × ℝ × ℝ

def source (z : Node) := Repeated.tilt (Repeated.vi z.1)
def rotation (z : Node) := Ehlers.phase z.2.2 (axis z.2.1)
def correction (z : Node) := clockShift z.2.1 z.2.2

/-- The signed twist extends smoothly at r = 0 when Δ stays positive. -/
def signedTwist (z : Node) :=
  -(Real.sqrt 12 * z.1 2 / Real.sqrt (Repeated.vi z.1).delta)

/-- U, signed twist, and EU after the nonlinear transformation. -/
def curvatureJet (z : Node) : Jet :=
  let a := source z
  let h := rotation z
  (Ehlers.spin h a.U, signedTwist z,
    Ehlers.spinRate h (Ehlers.T a.U) a.U ((-a.c) • a.B))

def timeVector (z : Node) : Node :=
  (field z.1, 2*(1+z.1 0)*z.2.1 - 2*Real.sqrt 3*z.1 4, -2*(1+z.1 0)*z.2.2)
def pVector : Node := (0,0,1)

def timeClock (z : Node) :=
  6 - (Repeated.vi z.1).d*(source z).N + fderiv ℝ correction z (timeVector z)

def pClock (z : Node) := fderiv ℝ correction z pVector

def factor (z : Node) :=
  coefficient (curvatureJet z) (fderiv ℝ curvatureJet z (timeVector z))
    (fderiv ℝ curvatureJet z pVector) (timeClock z) (pClock z)

def admissible (z : Node) : Prop :=
  (Repeated.vi z.1).d ≠ 0 ∧ 0 < (Repeated.vi z.1).delta ∧ 1 - (source z).e^2 ≠ 0

private theorem phase_den (z : Node) :
    Ehlers.den z.2.2 (axis z.2.1) ≠ 0 := Ehlers.den_ne _ (by simp [axis])

theorem correction_smooth (z : Node) : ContDiffAt ℝ 1 correction z := by
  have hn := (Complex.normSq_pos.mpr (phase_den z)).ne'
  unfold correction clockShift
  apply ContDiffAt.neg
  refine ContDiffAt.log ?_ hn
  simp only [Ehlers.den, axis, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  fun_prop

theorem rotation_smooth (z : Node) : ContDiffAt ℝ 1 rotation z := by
  have hd : ContDiff ℝ 1 (fun w : Node => Ehlers.den w.2.2 (axis w.2.1)) := by
    have hc : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
    simp only [Ehlers.den, axis, Complex.mk_eq_add_mul_I]
    fun_prop
  unfold rotation Ehlers.phase
  simp only [div_eq_mul_inv]
  exact ((Complex.conjCLE.contDiff.comp hd).mul (hd.inv phase_den)).contDiffAt

variable {z : Node}

theorem source_N_smooth (h : admissible z) : ContDiffAt ℝ 1 (fun w => (source w).N) z := by
  change ContDiffAt ℝ 1 (fun w : Node => 12 * (w.1 2)^2 / (Repeated.vi w.1).delta) z
  refine ContDiffAt.div ?_ ?_ h.2.1.ne'
  · fun_prop
  · simp only [VI.delta, Repeated.vi]
    fun_prop

private theorem source_U_smooth (h : admissible z) :
    ContDiffAt ℝ 1 (fun w => (source w).U) z := by
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ 1 (fun w : Node =>
    2 * (Repeated.vi w.1).num i / (Repeated.vi w.1).delta) z
  refine ContDiffAt.div ?_ ?_ h.2.1.ne'
  · fin_cases i <;> simp [Repeated.vi, VI.num] <;> fun_prop
  · simp only [VI.delta, Repeated.vi]
    fun_prop

private theorem source_c_smooth (h : admissible z) :
    ContDiffAt ℝ 1 (fun w => (source w).c) z := by
  change ContDiffAt ℝ 1 (fun w : Node => w.1 5 / (2-w.1 1)) z
  exact ContDiffAt.div (by fun_prop) (by fun_prop) h.1

private theorem source_B_smooth (h : admissible z) :
    ContDiffAt ℝ 1 (fun w => (source w).B) z := by
  have hu := source_U_smooth h
  have hn := source_N_smooth h
  have he : ContDiffAt ℝ 1 (fun w => (source w).e) z := (by
    simp only [Base.e, show ∀ w, (source w).h = 1 from fun _ => rfl, one_mul]
    exact source_c_smooth h)
  have hi := h.2.2
  refine contDiffAt_pi.mpr fun i => ?_
  fin_cases i <;> simp [Base.B, unmix, Transition.Tilt.mix, J, F] <;> fun_prop (disch := assumption)

theorem jet_smooth (h : admissible z) : ContDiffAt ℝ 1 curvatureJet z := by
  have hu := source_U_smooth h
  have hc := source_c_smooth h
  have hb := source_B_smooth h
  have hr := rotation_smooth z
  have hr₁ : ContDiffAt ℝ 1 (fun w => (rotation w).re) z :=
    Complex.reCLM.contDiff.contDiffAt.comp z hr
  have hr₂ : ContDiffAt ℝ 1 (fun w => (rotation w).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z hr
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_)
    (ContDiffAt.prodMk ?_ (contDiffAt_pi.mpr fun i => ?_))
  · fin_cases i <;> simp [Ehlers.spin, Ehlers.T, Ehlers.V, Complex.mk_eq_add_mul_I] <;> fun_prop
  · unfold signedTwist
    refine ContDiffAt.neg (ContDiffAt.div (by fun_prop)
      (ContDiffAt.sqrt ?_ h.2.1.ne') (Real.sqrt_pos.mpr h.2.1).ne')
    simp only [VI.delta, Repeated.vi]
    fun_prop
  · fin_cases i <;> simp [Ehlers.spinRate, Ehlers.spin, Ehlers.T, Ehlers.V,
      Ehlers.turn, Complex.mk_eq_add_mul_I] <;> fun_prop

theorem factor_continuous (h : admissible z) (hf : (scalars (curvatureJet z)).1 ≠ 0) :
    ContinuousAt factor z := by
  have ht : ContinuousAt timeVector z := by
    have hh := BianchiZero.field_smooth.continuous
    unfold timeVector
    fun_prop
  have hd : ContinuousAt (fun w : Node => (Repeated.vi w.1).d) z := by
    simp only [Repeated.vi]
    fun_prop
  have hv := (jet_smooth h).continuousAt_fderiv one_ne_zero
  have hw := (correction_smooth z).continuousAt_fderiv one_ne_zero
  have hc : ContinuousAt timeClock z :=
    (continuousAt_const.sub (hd.mul (source_N_smooth h).continuousAt)).add (hw.clm_apply ht)
  exact coefficient_limit (jet_smooth h).continuousAt (hv.clm_apply ht)
    (hv.clm_apply continuousAt_const) hc (hw.clm_apply continuousAt_const) hf

end Nonlinear.Wedge
