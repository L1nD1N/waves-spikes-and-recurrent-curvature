module
public import Transition.LiftDynamics
public import Transition.Curved

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set Filter

/-! Reconstruction on the whole closed interval. There is one common
spatial translation for all nonzero frequencies and all incoming data.
Unlike the section with zero lapse-speed variation on every cut,
the mode below satisfies all three unreduced evolution equations. -/

variable {m L ε κ : ℝ} {b : ℝ → Shear.Frame} {q : VI}
    {A : ℝ → Base ℝ} {R : ℝ → ℝ} {P : ℝ → Uniform.Op}

structure Translation (L : ℝ) (B : ℝ → Base ℂ) (φ : ℝ → ℝ) : Prop where
  cont : Continuous φ
  center : φ 0 = 0
  deriv : ∀ t ∈ Icc (-L) L, HasDerivAt (fun s => (φ s : ℂ))
    (scale B t * (B t).shiftRate) t

structure Lifted (L κ : ℝ) (B : ℝ → Base ℂ) (φ : ℝ → ℝ)
    (x : ℝ → Aug ℂ) (v : ℝ → Mode ℂ) (p w : ℝ → ℂ) : Prop where
  initial : (v (-L)).2.2 = 0
  same : ∀ t ∈ Icc (-L) L,
    (B t).augment (freq κ) (v t) = phase κ φ t • x t
  constraint : ∀ t ∈ Icc (-L) L, (B t).lin (freq κ) (v t) = 0
  recover : ∀ t ∈ Icc (-L) L, (B t).pError (freq κ) (v t) (p t) = 0 ∧
    (B t).qError (freq κ) (v t) (p t) (w t) = 0
  motion : ∀ t ∈ Icc (-L) L, HasDerivWithinAt v
    (scale B t • (B t).rhs (freq κ) (v t)) (Icc (-L) L) t
  shapes : ∀ t ∈ Icc (-L) L,
    HasDerivWithinAt p (scale B t * Base.pRate (v t)) (Icc (-L) L) t ∧
    HasDerivWithinAt w (scale B t * (B t).qRate (v t) (p t) (w t)) (Icc (-L) L) t

theorem Window.jets (hw : Window m L ε b q A R) :
    ∀ t ∈ Icc (-L) L, MatchedJet (fun t => (Clock.matched L A R t).toComplex) t := by
  obtain ⟨_,_,h,_⟩ := hw.radius
  obtain ⟨_,_,_,hc,hz⟩ := hw.regular 0 h.zero_mem
  exact fun _ ht => matched_jet hw.evolution h.toData hc hz ht

theorem Window.translation (hw : Window m L ε b q A R) :
    ∃ φ, Translation L (fun t => (Clock.matched L A R t).toComplex) φ := by
  obtain ⟨_,_,h,_⟩ := hw.radius
  obtain ⟨φ,hφ,hz,hd⟩ := spatial_translation h.length hw.jets
  exact ⟨φ,hφ,hz,hd⟩

theorem Window.lift (hw : Window m L ε b q A R) {φ : ℝ → ℝ}
    (hφ : Translation L (fun t => (Clock.matched L A R t).toComplex) φ)
    (hk : 0 < κ) (hP : Physical m κ L ε b (Clock.matched L A R) P)
    (z : Uniform.Space)
    (hz : (Clock.matched L A R (-L)).toComplex.Admissible (freq κ) (Uniform.pack.symm z)) :
    ∃ v p w, Lifted L κ (fun t => (Clock.matched L A R t).toComplex) φ
      (fun t => Uniform.pack.symm (P t z)) v p w := by
  let D := Clock.matched L A R
  let B := fun t => (D t).toComplex
  let x := fun t => Uniform.pack.symm (P t z)
  let y := fun t => phase κ φ t • x t
  let unpack := Uniform.pack.symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  obtain ⟨_,_,h,he⟩ := hw.radius
  have hj : ∀ t ∈ Icc (-L) L, MatchedJet B t := hw.jets
  have hω : freq κ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk.ne') Complex.I_ne_zero
  have hd (t : ℝ) : (B t).denom (freq κ) ≠ 0 := (D t).denom_ne κ hk.ne'
  have hc := Uniform.matched_continuous hw.evolution h he hk.ne'
  have hsol := hP.solves.solves z
  have hx : ContinuousOn x (Icc (-L) L) := unpack.continuous.comp_continuousOn hsol.cont
  have hp : Continuous (phase κ φ) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ.cont))
  have hy : ContinuousOn y (Icc (-L) L) := hp.continuousOn.smul hx
  have ha (t : ℝ) (ht : t ∈ Icc (-L) L) : (B t).Admissible (freq κ) (x t) :=
    hP.constrained z hz t ht
  have dx (t : ℝ) (ht : t ∈ Icc (-L) L) :
      HasDerivWithinAt x ((B t).augMatched (freq κ) (Real.exp (-t)) (x t)) (Icc (-L) L) t := by
    have H := derivative_closed h.length hsol.cont (hc.clm_apply hsol.cont) hsol.deriv t ht
    apply (unpack.hasFDerivAt.comp_hasDerivWithinAt t H).congr_deriv
    change Uniform.pack.symm
      (Uniform.full D (fun s => Real.exp (-s)) κ t (P t z)) = _
    have He := Uniform.full_apply D (fun s => Real.exp (-s)) κ t (x t)
    rw [show Uniform.pack (x t) = P t z from Uniform.pack.apply_symm_apply _] at He
    rw [He, Uniform.pack.symm_apply_apply]
  obtain ⟨r,_,hzr,dr⟩ := gauge_parameter h.length hj (fun t _ => hd t) hy
  let v := fun t => restore (B t) (freq κ) (y t) (r t)
  let p := fun t => (B t).pRead (freq κ) (v t)
  let w := fun t => (B t).qRead (freq κ) (v t) (p t)
  have heq (t : ℝ) (ht : t ∈ Icc (-L) L) :=
    restore_eq (B t) (freq κ) (y t) (r t) (hj t ht).tilt (hj t ht).speed hω
      (hj t ht).constraint (hd t) (admissible_scalar (ha t ht) (phase κ φ t))
  have hv (t : ℝ) (ht : t ∈ Icc (-L) L) :
      HasDerivWithinAt v (scale B t • (B t).rhs (freq κ) (v t)) (Icc (-L) L) t :=
    restore_deriv (x := y) (hd t) (unphase (hj t ht) (hφ.deriv t ht) (ha t ht) (dx t ht))
      (matched_line hw.evolution h.toData ht (freq κ)) (dr t ht)
  have hω' (t : ℝ) : freq κ + 3 * (B t).h ≠ 0 := by
    intro H
    exact hk.ne' (by simpa [freq,B,Base.toComplex] using congrArg Complex.im H)
  refine ⟨v,p,w,?_,fun t ht => (heq t ht).2,fun t ht => (heq t ht).1,?_,hv,?_⟩
  · simp [v,restore,hzr,rep]
  · intro t ht
    exact ((B t).recover_iff (freq κ) (hj t ht).speed hω (hω' t)
      (v t) (p t) (w t)).mpr ⟨rfl,rfl⟩
  · intro t ht
    exact read_deriv (hj t ht) (hj t ht).dh hω (hω' t) (hv t ht)

theorem Window.common_lift (hw : Window m L ε b q A R) :
    let D := Clock.matched L A R
    let B := fun t => (D t).toComplex
    ∃ φ, Translation L B φ ∧ ∀ κ > (0:ℝ), ∃ P, Physical m κ L ε b D P ∧
      ∀ z : Uniform.Space, (B (-L)).Admissible (freq κ) (Uniform.pack.symm z) →
        ∃ v p w, Lifted L κ B φ (fun t => Uniform.pack.symm (P t z)) v p w := by
  obtain ⟨φ,hφ⟩ := hw.translation
  refine ⟨φ,hφ,?_⟩
  intro κ hk
  obtain ⟨P,hP⟩ := hw.waves κ hk
  exact ⟨P,hP,hw.lift hφ hk hP⟩

theorem experiment_lift (H : Curved.Experiment L ε b q A R P) :
    let D := Clock.matched L A R
    let B := fun t => (D t).toComplex
    ∃ φ v p w, Translation L B φ ∧
      Lifted L (Weyl.frequency L) B φ (Curved.mode L D P) v p w := by
  obtain ⟨φ,hφ⟩ := H.window.translation
  obtain ⟨v,p,w,h⟩ := H.window.lift hφ (Curved.freq_pos L) H.actual _
    (Curved.initial_admissible L _ _ H.actual.entry.2)
  exact ⟨φ,v,p,w,hφ,h⟩

end Transition.Passage
