module
public import Bianchi32.OccCuspTerminal

@[expose] public section
noncomputable section
namespace Bianchi32.Central
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport
open scoped Real Topology

/-! A signed lift of the logarithmic chart. The real angle is allowed
to cross either end of the principal branch. The sign of the physical
shear is constant along each curve. -/

variable {b : Bool} {v y : ℝ} {x : Vec}

def rapid (v : ℝ) : ℝ := Real.arsinh (√(Real.exp v ^ 2 - 1))

theorem rapid_inner (hv : 0 < v) : 0 < Real.exp v ^ 2 - 1 := by
  nlinarith [Real.one_lt_exp_iff.mpr hv]

theorem rapid_pos (hv : 0 < v) : 0 < rapid v :=
  Real.arsinh_pos_iff.mpr (Real.sqrt_pos.mpr (rapid_inner hv))

theorem rapid_cosh (hv : 0 < v) : Real.cosh (rapid v) = Real.exp v := by
  rw [rapid, Real.cosh_arsinh, Real.sq_sqrt (rapid_inner hv).le,
    add_sub_cancel, Real.sqrt_sq (Real.exp_pos _).le]

theorem rapid_abs (y : ℝ) : rapid (Real.log (Real.cosh y)) = |y| := by
  rw [rapid, Real.exp_log (Real.cosh_pos _), Real.cosh_sq,
    add_sub_cancel_right, Real.sqrt_sq_eq_abs]
  by_cases h : 0 < y
  · rw [abs_of_pos (Real.sinh_pos_iff.mpr h), Real.arsinh_sinh, abs_of_pos h]
  · have hs : Real.sinh y ≤ 0 := not_lt.mp (mt Real.sinh_pos_iff.mp h)
    rw [abs_of_nonpos hs, ← Real.sinh_neg, Real.arsinh_sinh, abs_of_nonpos (not_lt.mp h)]

@[fun_prop] theorem rapid_cont : Continuous rapid :=
  Real.continuous_arsinh.comp (by fun_prop)

theorem rapid_smooth (hv : 0 < v) : ContDiffAt ℝ ⊤ rapid v :=
  Real.contDiff_arsinh.contDiffAt.comp (f := fun z => √(Real.exp z ^ 2 - 1)) v
    (ContDiffAt.sqrt (by fun_prop) (rapid_inner hv).ne')

def liftCoords (b : Bool) (x : Vec) : Vec :=
  ![x 0,x 1,if b then rapid (x 2) else -rapid (x 2),if b then x 3 else -x 3]

def decode (b : Bool) (x : Vec) : Data :=
  ⟨LogVol.chart (liftCoords b x),LogVol.chart_pos _⟩

@[fun_prop] theorem lift_cont (b : Bool) : Continuous (liftCoords b) := by
  apply continuous_pi
  intro i
  cases b <;> fin_cases i <;> simp [liftCoords] <;> fun_prop

@[fun_prop] theorem decode_cont (b : Bool) : Continuous (decode b) :=
  (LogVol.continuous_chart.comp (lift_cont b)).subtype_mk _

theorem lift_smooth (b : Bool) (hv : 0 < x 2) : ContDiffAt ℝ ⊤ (liftCoords b) x := by
  have h : ContDiffAt ℝ ⊤ (fun z : Vec => rapid (z 2)) x :=
    (rapid_smooth hv).comp (f := fun z : Vec => z 2) x (by fun_prop)
  apply contDiffAt_pi.mpr
  intro i
  cases b <;> fin_cases i <;> simp [liftCoords] <;> first | exact h | exact h.neg | fun_prop

theorem decode_signed (d : Data) (hb : 0 < yy (stateOf d.val) ↔ b = true) :
    decode b (LogVol.signedScaled 1 d.val) = d := by
  have he : liftCoords b (LogVol.signedScaled 1 d.val) = LogVol.coords d.val := by
    ext i
    cases b
    · have h : yy (stateOf d.val) ≤ 0 := not_lt.mp (fun h => Bool.false_ne_true (hb.mp h))
      fin_cases i <;> simp [liftCoords,LogVol.signedScaled,LogVol.coords,
        LogVol.vv_eq,rapid_abs,abs_of_nonpos h,not_lt.mpr h]
    · have h := hb.mpr rfl
      fin_cases i <;> simp [liftCoords,LogVol.signedScaled,LogVol.coords,
        LogVol.vv_eq,rapid_abs,abs_of_pos h,h]
  apply Subtype.ext
  change LogVol.chart _ = d.val
  rw [he, LogVol.chart_coords d.property]

open LogVol in
theorem chart_smooth (hr : 0 < radSq x) : ContDiffAt ℝ ⊤ chart x := by
  have hR : ContDiffAt ℝ ⊤ R x :=
    ContDiffAt.sqrt (show ContDiffAt ℝ ⊤ radSq x by unfold radSq LogVol.L A; fun_prop) hr.ne'
  have hW : ContDiffAt ℝ ⊤ LogVol.W x := by
    unfold LogVol.W
    fun_prop (disch := exact (Real.cosh_pos _).ne')
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [chart,LogVol.L,A] <;> fun_prop

theorem radius_pos (hm : 1 ≤ x 0) (hu : 1 ≤ x 1) : 0 < LogVol.radSq x := by
  have hs {u : ℝ} (h : 1 ≤ u) : Real.exp (-u) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp u]
  apply (LogVol.radSq_pos_iff _).mpr
  nlinarith [hs hm, hs hu, Real.exp_pos (-x 0), Real.exp_pos (-x 1)]

theorem decode_smooth (b : Bool) (hm : 1 ≤ x 0) (hu : 1 ≤ x 1) (hv : 0 < x 2) :
    ContDiffAt ℝ ⊤ (fun z => (decode b z).val) x :=
  (chart_smooth (radius_pos (x := liftCoords b x) hm hu)).comp x (lift_smooth b hv)

end Bianchi32.Central
