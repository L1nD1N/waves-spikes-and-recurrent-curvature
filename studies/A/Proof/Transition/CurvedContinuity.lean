module
public import Transition.CurvedBase
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Transition.Curved
open Tilt Filter
open scoped Topology

/-! # Continuity of the curvature measurements

The arguments are the four real background coordinates of Passage.point
and one complex augmented mode. The signed twist is only evaluated through
the continuous map N ↦ −√N. The differential is taken in the jet variables
of traces, so this argument includes the zero-twist limit.
-/

abbrev CurvatureInput := Passage.Points × Aug ℂ
private def bg (z : CurvatureInput) := Passage.decode z.1

section Algebra
variable {K : Type*} [NormedField K] {z : CurvatureInput}

private theorem cont_J {f : CurvatureInput → Vec K} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => J (f x)) z := by
  rw [continuousAt_pi] at hf ⊢
  intro i
  fin_cases i <;> simp [J] <;> exact hf _

private theorem cont_Fu {u v : CurvatureInput → Vec K} {N : CurvatureInput → K}
    (hu : ContinuousAt u z) (hn : ContinuousAt N z) (hv : ContinuousAt v z) :
    ContinuousAt (fun x => Fu (u x) (N x) (v x)) z := by
  rw [continuousAt_pi] at hu hv ⊢
  intro i
  fin_cases i <;> simp [Fu] <;> fun_prop

private theorem cont_unmix {e : CurvatureInput → K} {v : CurvatureInput → Vec K}
    (he : ContinuousAt e z) (hv : ContinuousAt v z) (hs : 1-e z^2 ≠ 0) :
    ContinuousAt (fun x => unmix (e x) (v x)) z :=
  ((continuousAt_const.sub (he.pow 2)).inv₀ hs).smul (hv.add (he.neg.smul (cont_J hv)))

end Algebra

section Jet
variable {z : CurvatureInput}

private theorem cont_e (z : CurvatureInput) : ContinuousAt (fun x => (bg x).e) z := by
  simp only [Base.e, bg, Passage.decode]
  fun_prop

private theorem cont_M (z : CurvatureInput) : ContinuousAt (fun x => (bg x).M) z := by
  simp only [Base.M, dot, bg, Passage.decode]
  fun_prop

private theorem cont_lam (z : CurvatureInput) : ContinuousAt (fun x => (bg x).lam) z := by
  simp only [Base.lam, bg, Passage.decode]
  fun_prop

private theorem cont_twist (z : CurvatureInput) : ContinuousAt (fun x => twist (bg x)) z := by
  simp only [twist, bg, Passage.decode]
  fun_prop

private theorem cont_B (hs : 1-(bg z).e^2 ≠ 0) :
    ContinuousAt (fun x => (bg x).B) z := by
  unfold Base.B
  refine cont_unmix (cont_e z) ?_ hs
  rw [continuousAt_pi]
  intro i
  fin_cases i <;> simp [F, bg, Passage.decode] <;> fun_prop

private theorem cont_accel (hs : 1-(bg z).e^2 ≠ 0) :
    ContinuousAt (fun x => accel (bg x)) z := by
  have hu : ContinuousAt (fun x => (bg x).U) z := by unfold bg Passage.decode; fun_prop
  have hn : ContinuousAt (fun x => (bg x).N) z := by unfold bg Passage.decode; fun_prop
  have hb := cont_B hs
  exact cont_unmix (cont_e z)
    (((cont_Fu hu hn hb).add (((cont_M z).mul hn).smul hu)).sub
      (((cont_lam z).mul (cont_e z)).smul (cont_J hb))) hs

private theorem cont_state (hs : 1-(bg z).e^2 ≠ 0) :
    ContinuousAt (fun x => state (bg x)) z :=
  continuousAt_fst.fst.prodMk ((cont_twist z).prodMk ((cont_e z).neg.smul (cont_B hs)))

private theorem cont_motion (hs : 1-(bg z).e^2 ≠ 0) :
    ContinuousAt (fun x => motion (bg x)) z :=
  (cont_B hs).prodMk (((cont_M z).mul (cont_twist z)).prodMk
    ((cont_e z).neg.smul (((cont_lam z).smul (cont_B hs)).add (cont_accel hs))))

private theorem cont_part (imag : Bool) : Continuous (part imag) := by
  cases imag
  · exact Complex.continuous_re
  · exact Complex.continuous_im

private theorem cont_spatial (hs : 1-(bg z).e^2 ≠ 0) (κ : ℝ) :
    ContinuousAt (fun x => spatial (bg x) κ x.2) z := by
  have hu : ContinuousAt (fun x => (bg x).toComplex.U) z := by
    rw [continuousAt_pi]
    intro i
    simp only [Base.toComplex,bg,Passage.decode]
    fun_prop
  have hn : ContinuousAt (fun x => (bg x).toComplex.N) z := by
    simp only [Base.toComplex,bg,Passage.decode]
    fun_prop
  have he : ContinuousAt (fun x => (bg x).toComplex.e) z := by
    simp only [Base.e,Base.toComplex,bg,Passage.decode]
    fun_prop
  have hc : ContinuousAt (fun x => freq κ*(bg x).toComplex.c) z := by
    simp only [Base.toComplex,bg,Passage.decode]
    fun_prop
  have hv : ContinuousAt (fun x : CurvatureInput => x.2.1) z := by fun_prop
  have hb : ContinuousAt (fun x : CurvatureInput => x.2.2.1) z := by fun_prop
  have hd : ContinuousAt (fun x => directional (bg x) κ x.2) z :=
    cont_unmix he (((hc.smul (cont_J hv)).add (cont_Fu hu hn hv)).add ((hn.mul hb).smul hu))
      ((bg z).toComplex_tilt hs)
  exact (hc.smul hv).sub (he.smul hd)

private theorem cont_perturb (hs : 1-(bg z).e^2 ≠ 0) (κ : ℝ) (imag : Bool) :
    ContinuousAt (fun x => perturb (bg x) κ x.2 imag) z := by
  have hp := cont_part imag
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ((cont_twist z).mul ?_) ?_)
  · rw [continuousAt_pi]
    intro i
    exact hp.continuousAt.comp (by fun_prop : ContinuousAt (fun x : CurvatureInput => x.2.1 i) z)
  · exact hp.continuousAt.comp (by fun_prop : ContinuousAt (fun x : CurvatureInput => x.2.2.1) z)
  · rw [continuousAt_pi]
    intro i
    exact hp.continuousAt.comp (continuousAt_pi.mp (cont_spatial hs κ) i)

end Jet

section Rates
variable {z : CurvatureInput} {q d : CurvatureInput → Jet}

private theorem cont_slope (ht : ContDiff ℝ 1 traces)
    (hq : ContinuousAt q z) (hd : ContinuousAt d z) :
    ContinuousAt (fun x => slope (q x) (d x)) z :=
  ((ht.continuous_fderiv one_ne_zero).continuousAt.comp hq).clm_apply hd

private theorem cont_clock (ht : ContDiff ℝ 1 traces)
    (hq : ContinuousAt q z) (hd : ContinuousAt d z) (hk : 0 < (traces (q z)).1)
    {l : CurvatureInput → ℝ} (hl : ContinuousAt l z) :
    ContinuousAt (fun x => clock (q x) (d x) (l x)) z :=
  ((cont_slope ht hq hd).fst.div (ht.continuous.continuousAt.comp hq).fst hk.ne').sub hl

private theorem cont_rate (ht : ContDiff ℝ 1 traces) (s : Weyl.Degree)
    (hq : ContinuousAt q z) (hd : ContinuousAt d z) (hk : 0 < (traces (q z)).1) :
    ContinuousAt (fun x => rate s (q x) (d x)) z := by
  have hr : ContinuousAt (fun x => traces (q x)) z := ht.continuous.continuousAt.comp hq
  have hv := cont_slope ht hq hd
  cases s
  · exact (hv.snd.fst.sub ((hr.snd.fst.mul hv.fst).div hr.fst hk.ne')).div hr.fst hk.ne'
  · have hs := Real.sqrt_pos.mpr hk
    exact (hv.snd.snd.sub (((continuousAt_const.mul hr.snd.snd).mul hv.fst).div hr.fst
      hk.ne')).div (hr.fst.mul hr.fst.sqrt) (mul_pos hk hs).ne'

private theorem cont_speed (ht : ContDiff ℝ 1 traces)
    (hs : 1-(bg z).e^2 ≠ 0) (hr : Regular (bg z)) :
    ContinuousAt (fun x => speed (bg x)) z := by
  have hX : ContinuousAt (fun x => (bg x).U 0) z := by unfold bg Passage.decode; fun_prop
  exact cont_clock ht (cont_state hs) (cont_motion hs) hr.1
    (continuousAt_const.mul (((cont_M z).sub continuousAt_const).sub (hX.div_const _)))

private theorem cont_response (ht : ContDiff ℝ 1 traces)
    (hs : 1-(bg z).e^2 ≠ 0) (hr : Regular (bg z)) (s : Weyl.Degree)
    (κ : ℝ) (imag : Bool) :
    ContinuousAt (fun x => response s (bg x) κ x.2 imag) z := by
  have hq := cont_state hs
  have hp := cont_perturb hs κ imag
  have hv : ContinuousAt (fun x : CurvatureInput => varLapse x.2 imag) z :=
    (cont_part imag).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x : CurvatureInput => x.2.2.1-x.2.2.2/2) z)
  exact (cont_rate ht s hq hp hr.1).sub
    (((cont_rate ht s hq (cont_motion hs) hr.1).div (cont_speed ht hs hr) hr.2.ne').mul
      (cont_clock ht hq hp hr.1 (continuousAt_const.mul hv)))

end Rates

private theorem cont_contrast {z : CurvatureInput} (ht : ContDiff ℝ 1 traces)
    (hs : 1-(bg z).e^2 ≠ 0) (hr : Regular (bg z)) (s : Weyl.Degree) (κ : ℝ) :
    ContinuousAt (fun x => contrast s (bg x) κ x.2) z := by
  have H (i : Bool) : ContinuousAt (fun x => (response s (bg x) κ x.2 i : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp (cont_response ht hs hr s κ i)
  exact (H false).add (continuousAt_const.mul (H true))

private theorem cont_gradient {z : CurvatureInput} (ht : ContDiff ℝ 1 traces)
    (hs : 1-(bg z).e^2 ≠ 0) (hr : Regular (bg z)) (s : Weyl.Degree) (κ : ℝ) :
    ContinuousAt (fun x => gradient s (bg x) κ x.2) z := by
  have hc := cont_speed ht hs hr
  have htau : ContinuousAt (fun x => (bg x).c) z := by unfold bg Passage.decode; fun_prop
  have hg : ContinuousAt (fun x => κ*(bg x).c/((1-(bg x).e^2)*speed (bg x))) z :=
    (continuousAt_const.mul htau).div
      ((continuousAt_const.sub ((cont_e z).pow 2)).mul hc) (mul_ne_zero hs hr.2.ne')
  exact (Complex.continuous_ofReal.continuousAt.comp hg).mul (cont_contrast ht hs hr s κ)

private theorem reg_nhds {z : CurvatureInput} (ht : ContDiff ℝ 1 traces)
    (hs : 1-(bg z).e^2 ≠ 0) (hr : Regular (bg z)) :
    ∀ᶠ x in 𝓝 z, Regular (bg x) := by
  have hK : ContinuousAt (fun x => traces (state (bg x))) z :=
    ht.continuous.continuousAt.comp (cont_state hs)
  have hc := cont_speed ht hs hr
  have h₁ : ∀ᶠ x in 𝓝 z, 0 < (traces (state (bg x))).1 :=
    hK.fst.tendsto.eventually (lt_mem_nhds hr.1)
  have h₂ : ∀ᶠ x in 𝓝 z, 0 < speed (bg x) :=
    hc.tendsto.eventually (lt_mem_nhds hr.2)
  exact h₁.and h₂

/-- Nondegeneracy of the limiting clock persists, and both complex
responses converge. The same proof covers either Weyl degree. -/
theorem contrast_limit {a : ℕ → Base ℝ} {a₀ : Base ℝ}
    {v : ℕ → Aug ℂ} {v₀ : Aug ℂ} {l : Filter ℕ}
    (ht : ContDiff ℝ 1 traces) (hs : 1-a₀.e^2 ≠ 0) (hr : Regular a₀)
    (ha : Tendsto (fun n => Passage.point (a n)) l (𝓝 (Passage.point a₀)))
    (hv : Tendsto v l (𝓝 v₀)) (s : Weyl.Degree) (κ : ℝ) :
    (∀ᶠ n in l, Regular (a n)) ∧
      Tendsto (fun n => contrast s (a n) κ (v n)) l (𝓝 (contrast s a₀ κ v₀)) ∧
      Tendsto (fun n => gradient s (a n) κ (v n)) l (𝓝 (gradient s a₀ κ v₀)) := by
  let z : CurvatureInput := (Passage.point a₀, v₀)
  have hz : Tendsto (fun n => (Passage.point (a n), v n)) l (𝓝 z) := ha.prodMk_nhds hv
  have hs' : 1-(bg z).e^2 ≠ 0 := hs
  have hr' : Regular (bg z) := hr
  have H₁ := hz.eventually (reg_nhds ht hs' hr')
  have H₂ := (cont_contrast ht hs' hr' s κ).tendsto.comp hz
  have H₃ := (cont_gradient ht hs' hr' s κ).tendsto.comp hz
  exact ⟨H₁,H₂,H₃⟩

end Transition.Curved
