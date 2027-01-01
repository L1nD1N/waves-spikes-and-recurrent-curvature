module
public import Transition.PassagePreserveRates
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set

/-! The two defects along an actual augmented trajectory. The background
has two-sided derivatives. A right derivative suffices for the wave. -/

def scale (B : ℝ → Base ℂ) (t : ℝ) := ((B t).logRate (Real.exp (-t)))⁻¹

/-- A background jet in matched time. -/
structure MatchedJet (B : ℝ → Base ℂ) (s : ℝ) : Prop where
  dU : ∀ i, HasDerivAt (fun t => (B t).U i) (scale B s * (B s).B i) s
  de : HasDerivAt (fun t => (B t).e) (scale B s * ((B s).lam * (B s).e)) s
  dc : HasDerivAt (fun t => (B t).c) (scale B s * ((B s).lam * (B s).c)) s
  dN : HasDerivAt (fun t => (B t).N) (scale B s * (2 * (B s).N * (B s).M)) s
  tilt : 1 - (B s).e^2 ≠ 0
  speed : (B s).c ≠ 0
  constraint : (B s).constraint = 0
  vi : (B s).U 2 + (B s).e * ((B s).U 0 + 4) = 0

def balancePath (B : ℝ → Base ℂ) (ω : ℂ) (x : ℝ → Aug ℂ) (t : ℝ) :=
  (B t).balance ω (x t).1 (x t).2.1

def primitivePath (B : ℝ → Base ℂ) (ω : ℂ) (x : ℝ → Aug ℂ) (t : ℝ) :=
  (B t).primitive ω (x t).1 (x t).2.2

private theorem balance_eq (a : Base ℂ) (ω : ℂ) (f : Vec ℂ) (b : ℂ) :
    a.balance ω f b =
      a.coeff ω * b + (dot a.U (J f) + a.e * dot a.U f) / 2 := by
  simp only [Base.balance, Base.lin, mul_zero, sub_zero, mix, J_add, J_smul,
    J_J, dot_add, dot_smul]

variable {B : ℝ → Base ℂ} {s : ℝ} {S : Set ℝ} {x : ℝ → Aug ℂ} {dx : Aug ℂ}

private theorem first_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ → E × F} {dv : E × F}
    (h : HasDerivWithinAt v dv S s) :
    HasDerivWithinAt (fun t => (v t).1) dv.1 S s :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivWithinAt s h

private theorem second_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {v : ℝ → E × F} {dv : E × F}
    (h : HasDerivWithinAt v dv S s) :
    HasDerivWithinAt (fun t => (v t).2) dv.2 S s :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivWithinAt s h

private theorem dDot {u v : ℝ → Vec ℂ} {du dv : Vec ℂ}
    (hu : ∀ i, HasDerivWithinAt (fun t => u t i) (du i) S s)
    (hv : ∀ i, HasDerivWithinAt (fun t => v t i) (dv i) S s) :
    HasDerivWithinAt (fun t => dot (u t) (v t)) (dot du (v s) + dot (u s) dv) S s := by
  apply ((((hu 0).fun_mul (hv 0)).fun_add ((hu 1).fun_mul (hv 1))).fun_add
    ((hu 2).fun_mul (hv 2)) |>.fun_add ((hu 3).fun_mul (hv 3))).congr_deriv
  unfold dot
  ring

theorem MatchedJet.dBalance (h : MatchedJet B s) (ω : ℂ)
    (hx : HasDerivWithinAt x dx S s) :
    HasDerivWithinAt (balancePath B ω x)
      (scale B s * balanceDrift (B s) ω (x s) + (B s).balance ω dx.1 dx.2.1) S s := by
  have du : ∀ i, HasDerivWithinAt (fun t => (B t).U i) ((scale B s • (B s).B) i) S s :=
    fun i => (h.dU i).hasDerivWithinAt
  have df := hasDerivWithinAt_pi.mp (first_deriv hx)
  have dj : ∀ i, HasDerivWithinAt (fun t => J (x t).1 i) (J dx.1 i) S s := by
    intro i
    fin_cases i
    · exact df 2
    · exact df 3
    · exact df 0
    · exact df 1
  have db := first_deriv (second_deriv hx)
  have de := h.de.hasDerivWithinAt (s := S)
  have dq := (h.dc.hasDerivWithinAt.mul_const ω).fun_sub
    ((de.fun_mul h.dN.hasDerivWithinAt).div_const 2)
  have d₁ := dDot (u := fun t => (B t).U) (v := fun t => J (x t).1) du dj
  have d₂ := dDot (u := fun t => (B t).U) (v := fun t => (x t).1) du df
  unfold balancePath
  simp only [balance_eq]
  apply ((dq.fun_mul db).fun_add ((d₁.fun_add (de.fun_mul d₂)).div_const 2)).congr_deriv
  rw [dot_comm (scale B s • (B s).B) (J (x s).1),
    dot_comm (scale B s • (B s).B) (x s).1, dot_smul, dot_smul,
    dot_comm (x s).1 (B s).B, dot_comm (J (x s).1) (B s).B]
  simp only [balanceDrift, mix, J_add, J_smul, J_J, dot_add, dot_smul, Base.coeff]
  ring

theorem MatchedJet.dPrimitive (h : MatchedJet B s) (ω : ℂ)
    (hx : HasDerivWithinAt x dx S s) :
    HasDerivWithinAt (primitivePath B ω x)
      (scale B s * primitiveDrift (B s) ω (x s) + (B s).primitive ω dx.1 dx.2.2) S s := by
  have df := hasDerivWithinAt_pi.mp (first_deriv hx)
  have dp := second_deriv (second_deriv hx)
  apply (((h.dc.hasDerivWithinAt.const_mul ω).fun_mul dp).fun_sub
    ((df 2).fun_add (h.de.hasDerivWithinAt.fun_mul (df 0)))).congr_deriv
  simp only [primitiveDrift, Base.primitive]
  ring

private theorem path_continuous (ω : ℂ) (hB : ∀ s ∈ S, MatchedJet B s)
    (hx : ContinuousOn x S) :
    ContinuousOn (balancePath B ω x) S ∧ ContinuousOn (primitivePath B ω x) S ∧
    ContinuousOn (fun s => scale B s * balanceRate (B s)) S ∧
    ContinuousOn (fun s => scale B s * (B s).lam) S := by
  have cu (i) : ContinuousOn (fun s => (B s).U i) S :=
    fun s hs => ((hB s hs).dU i).continuousAt.continuousWithinAt
  have cc : ContinuousOn (fun s => (B s).c) S :=
    fun s hs => (hB s hs).dc.continuousAt.continuousWithinAt
  have ce : ContinuousOn (fun s => (B s).e) S :=
    fun s hs => (hB s hs).de.continuousAt.continuousWithinAt
  have cn : ContinuousOn (fun s => (B s).N) S :=
    fun s hs => (hB s hs).dN.continuousAt.continuousWithinAt
  have cf := continuousOn_pi.mp hx.fst
  have cj (i) : ContinuousOn (fun s => J (x s).1 i) S := by
    fin_cases i
    · exact cf 2
    · exact cf 3
    · exact cf 0
    · exact cf 1
  have cd {v : ℝ → Vec ℂ} (cv : ∀ i, ContinuousOn (fun t => v t i) S) :
      ContinuousOn (fun t => dot (B t).U (v t)) S :=
    ((((cu 0).mul (cv 0)).add ((cu 1).mul (cv 1))).add ((cu 2).mul (cv 2))).add
      ((cu 3).mul (cv 3))
  have cr : ContinuousOn (fun t => (Real.exp (-t) : ℂ)) S :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp continuous_id.neg).continuousOn
  have cm : ContinuousOn (fun t => 1 - (B t).e^2) S := continuousOn_const.sub (ce.pow 2)
  have ck : ContinuousOn (scale B) S := by
    unfold scale
    simp only [Base.logRate, inv_div]
    exact (cm.mul cr).div cc fun s hs => (hB s hs).speed
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold balancePath
    simp only [balance_eq]
    exact (((cc.mul continuousOn_const).sub ((ce.mul cn).div_const 2)).mul hx.snd.fst).add
      (((cd (v := fun s => J (x s).1) cj).add
        (ce.mul (cd (v := fun s => (x s).1) cf))).div_const 2)
  · exact ((continuousOn_const.mul cc).mul hx.snd.snd).sub ((cf 2).add (ce.mul (cf 0)))
  · have ct := ce.div cm fun s hs => (hB s hs).tilt
    exact ck.mul ((cn.sub continuousOn_const).add (((ct.mul ce).mul cn).div_const 2))
  · exact ck.mul ((cn.div_const 2).sub continuousOn_const)

variable {a b : ℝ}

private theorem zero_of_rate {f r : ℝ → ℂ}
    (hf : ContinuousOn f (Icc a b)) (hr : ContinuousOn r (Icc a b))
    (h₀ : f a = 0)
    (hd : ∀ s ∈ Ico a b, HasDerivWithinAt f (r s * f s) (Ici s) s) :
    ∀ t ∈ Icc a b, f t = 0 := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hr
  apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (f' := fun t => r t * f t) hf hd h₀
  intro s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hK s (Ico_subset_Icc_self hs)) (norm_nonneg _)

/-- Preservation at the level of a genuine trajectory, with no bound on
the width of the window or the norm of the transfer. -/
theorem admissible_path {ω : ℂ} (hw : ω ≠ 0)
    (hB : ∀ s ∈ Icc a b, MatchedJet B s)
    (hd : ∀ s ∈ Ico a b, (B s).denom ω ≠ 0)
    (hx : ContinuousOn x (Icc a b))
    (dx : ∀ s ∈ Ico a b,
      HasDerivWithinAt x ((B s).augMatched ω (Real.exp (-s)) (x s)) (Ici s) s)
    (hi : (B a).Admissible ω (x a)) :
    ∀ t ∈ Icc a b, (B t).Admissible ω (x t) := by
  obtain ⟨cf, cg, cr, cq⟩ := path_continuous ω hB hx
  have hr (s : ℝ) : (Real.exp (-s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hf : ∀ t ∈ Icc a b, balancePath B ω x t = 0 := by
    refine zero_of_rate cf cr hi.1 ?_
    intro s hs
    have H := hB s (Ico_subset_Icc_self hs)
    exact (H.dBalance ω (dx s hs)).congr_deriv
      (balance_matched _ _ _ _ H.tilt (hd s hs) H.speed (hr s) H.constraint H.vi)
  have hg : ∀ t ∈ Icc a b, primitivePath B ω x t = 0 := by
    refine zero_of_rate cg cq hi.2 ?_
    intro s hs
    have H := hB s (Ico_subset_Icc_self hs)
    exact (H.dPrimitive ω (dx s hs)).congr_deriv
      (primitive_matched _ _ _ _ H.tilt (hd s hs) H.speed (hr s) hw H.vi)
  exact fun t ht => ⟨hf t ht, hg t ht⟩

end Transition.Passage
