module
public import BianchiAttractor.Divergence
public import BianchiAttractor.Trapping
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! Lift a complete orbit through a power map without differentiating
a root at the zero sheet. -/

variable {m : ℕ} {y : Vec} {g : ℝ → State}

def speed (q : State) := 2-q 0-3*q 1

lemma ratio_deriv (hg : Path g) (ha : 0 < g 0 5) (t : ℝ) :
    HasDerivAt (fun u => g u 2/g u 5) (speed (g t)*(g t 2/g t 5)) t := by
  have hp := a_pos hg ha t
  convert! (hg.R' t).div (hg.A' t) hp.ne' using 1
  unfold speed K dA E D
  field_simp
  ring

lemma scalar_lift (hg : Path g) (ha : 0 < g 0 5) (w : ℝ)
    (hw : w^(m+1) = g 0 2/g 0 5) :
    ∃ s : ℝ → ℝ, s 0 = w ∧ (∀ t, s t^(m+1) = g t 2/g t 5) ∧
       ∀ t, HasDerivAt s (speed (g t)*s t/((m:ℝ)+1)) t := by
  let v := fun t => speed (g t)
  have hc : Continuous v := (show Continuous speed by unfold speed; fun_prop).comp hg.cont
  let u := fun t => ∫ z in (0:ℝ)..t, v z
  have hu (t : ℝ) : HasDerivAt u (v t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  let s := fun t => w*Real.exp (u t/((m:ℝ)+1))
  have hs : s 0 = w := by simp [s,u]
  have hd (t : ℝ) : HasDerivAt s (speed (g t)*s t/((m:ℝ)+1)) t := by
    convert! (((hu t).div_const ((m:ℝ)+1)).exp.const_mul w) using 1
    unfold s v
    ring
  refine ⟨s,hs,?_,hd⟩
  let e := fun t => s t^(m+1) - g t 2/g t 5
  have hz : e 0 = 0 := by simp [e,hs,hw]
  have he (t : ℝ) : HasDerivAt e (v t*e t) t := by
    convert! ((hd t).pow (m+1)).sub (ratio_deriv hg ha t) using 1
    simp only [e,v,Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    field_simp
  exact fun t => sub_eq_zero.mp (scalar_zero isOpen_univ isPreconnected_univ
    (f := e) (b := v) (fun _ _ => hc.continuousAt) (fun t _ => he t) (mem_univ 0) hz t trivial)

lemma first_three (m : ℕ) (y : Vec) (i : Fin 4) (hi : i ≠ 3) :
    let q := point m y
    let j := (![1,3,4,2] : Fin 4 → Fin 6) i
    lifted m y i = (field q j*q 5 - q j*field q 5)/q 5^2 := by
  have ha : 0 < amp m y := weight_pos _
  dsimp only
  rw [point_eq]
  fin_cases i <;> first | exact (hi rfl).elim | simp [lifted,drift,bend,field,radial]
  all_goals field_simp
  all_goals ring

lemma last_one (m : ℕ) (y : Vec) :
    lifted m y 3 = speed (point m y)*y 3/((m:ℝ)+1) := by
  simp [lifted,drift,bend,point_eq,speed]
  ring

theorem lift_path (hg : Path g) (h0 : g 0 = point m y) :
    ∃ f : ℝ → Vec, f 0 = y ∧ (∀ t, HasDerivAt f (lifted m (f t)) t) ∧
      ∀ t, point m (f t) = g t := by
  have ha : 0 < g 0 5 := h0.symm ▸ point_pos m y
  have hr : ratios (g 0) = spread m y := by rw [h0,point,ratios_stateOf]
  have hw : y 3^(m+1) = g 0 2/g 0 5 := congrFun hr.symm 3
  obtain ⟨s,hs,hs',hd⟩ := scalar_lift hg ha (y 3) hw
  let f := fun t => (![g t 1/g t 5,g t 3/g t 5,g t 4/g t 5,s t] : Vec)
  have he (t : ℝ) : point m (f t) = g t := by
    have hh : spread m (f t) = ratios (g t) := by
      ext i
      fin_cases i <;> simp [spread,f,ratios,hs']
    rw [point,hh,stateOf_ratios (hg.stays t) (a_pos hg ha t)]
  refine ⟨f,?_,?_,he⟩
  · ext i
    fin_cases i
    · exact congrFun hr 0
    · exact congrFun hr 1
    · exact congrFun hr 2
    · exact hs
  intro t
  apply hasDerivAt_pi.mpr
  intro i
  by_cases hi : i = 3
  · subst i
    rw [last_one,he]
    exact hd t
  rw [first_three m (f t) i hi]
  rw [he]
  have ha' := (a_pos hg ha t).ne'
  fin_cases i
  · exact (hg.at_i t 1).div (hg.at_i t 5) ha'
  · exact (hg.at_i t 3).div (hg.at_i t 5) ha'
  · exact (hg.at_i t 4).div (hg.at_i t 5) ha'
  · exact (hi rfl).elim

end BianchiAttractor

