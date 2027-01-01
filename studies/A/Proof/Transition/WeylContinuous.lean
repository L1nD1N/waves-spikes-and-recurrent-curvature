module
public import Transition.WeylEndpoint
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! Continuity of the curvature projection at a regular clock value. -/

variable {a q da H Y X p T : ℝ → ℝ} {x : ℝ}

@[fun_prop] theorem continuousAt_dot {u v : ℝ → Triple}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => dot (u t) (v t)) x := by
  unfold dot
  fun_prop

@[fun_prop] theorem continuousAt_electric (ha : ContinuousAt a x) (hq : ContinuousAt q x) :
    ContinuousAt (fun t => electric (a t) (q t)) x := by
  unfold electric b d j
  fun_prop

@[fun_prop] theorem continuousAt_magnetic (ha : ContinuousAt a x) (hq : ContinuousAt q x) :
    ContinuousAt (fun t => magnetic (a t) (q t)) x := by
  unfold magnetic b d j
  fun_prop

@[fun_prop] theorem continuousAt_de (ha : ContinuousAt a x) (hq : ContinuousAt q x)
    (hu : ContinuousAt da x) (hh : ContinuousAt H x) (hy : ContinuousAt Y x) :
    ContinuousAt (fun t => de (a t) (q t) (da t) (H t) (Y t)) x := by
  unfold de dj b d j
  fun_prop

@[fun_prop] theorem continuousAt_dm (ha : ContinuousAt a x) (hq : ContinuousAt q x)
    (hu : ContinuousAt da x) (hh : ContinuousAt H x) (hx : ContinuousAt X x) :
    ContinuousAt (fun t => dm (a t) (q t) (da t) (H t) (X t)) x := by
  unfold dm dj
  fun_prop

@[fun_prop] theorem continuousAt_F (ha : ContinuousAt a x) (hq : ContinuousAt q x) :
    ContinuousAt (fun t => F (a t) (q t)) x := by
  unfold F
  fun_prop

@[fun_prop] theorem continuousAt_dClock {l : ℝ → ℝ}
    (ha : ContinuousAt a x) (hq : ContinuousAt q x)
    (hu : ContinuousAt da x) (hh : ContinuousAt H x)
    (hy : ContinuousAt Y x) (hx : ContinuousAt X x) (hl : ContinuousAt l x)
    (hf : F (a x) (q x) ≠ 0) :
    ContinuousAt (fun t => dClock (a t) (q t) (da t) (H t) (Y t) (X t) (l t)) x := by
  unfold dClock DF
  fun_prop (disch := exact hf)

@[fun_prop] theorem continuousAt_dRead (s : Degree)
    (ha : ContinuousAt a x) (hq : ContinuousAt q x)
    (hu : ContinuousAt da x) (hh : ContinuousAt H x)
    (hy : ContinuousAt Y x) (hx : ContinuousAt X x)
    (hf : 0 < F (a x) (q x)) :
    ContinuousAt (fun t => dRead s (a t) (q t) (da t) (H t) (Y t) (X t)) x := by
  have hn := hf.ne'
  have hs := (mul_pos hf (Real.sqrt_pos.mpr hf)).ne'
  cases s <;> dsimp only [dRead,rate,G,J,DF,DG,DJ] <;> fun_prop (disch := assumption)

theorem continuousAt_contrast (s : Degree) (m : ℝ)
    (ha : ContinuousAt a x) (hq : ContinuousAt q x) (ht : ContinuousAt T x)
    (hu : ContinuousAt da x) (hh : ContinuousAt H x)
    (hy : ContinuousAt Y x) (hx : ContinuousAt X x) (hp : ContinuousAt p x)
    (hf : 0 < F (a x) (q x)) (hc : clockRate (a x) (q x) m (T x) ≠ 0) :
    ContinuousAt (fun t => contrast s (a t) (q t) m (T t) (da t)
      (H t) (Y t) (X t) (p t)) x := by
  have hn := hf.ne'
  unfold contrast project
  have hct : ContinuousAt (fun t => clockRate (a t) (q t) m (T t)) x := by
    unfold clockRate
    fun_prop (disch := assumption)
  fun_prop (disch := assumption)

end Transition.Weyl

