module
public import Transition.PassagePreservePath
public import Transition.OnShell

@[expose] public section
noncomputable section
namespace Transition.Passage
open Tilt Set Shear

/-! Transporting physical initial cuts through the matched six-dimensional
evolution. The kinematic background assumptions are made at the center.
The inverse clock supplies all background jets on the observation window. -/

variable {A : ℝ → Base ℝ} {R : ℝ → ℝ} {P : ℝ → Uniform.Op}
  {L ε κ a b t : ℝ} {v : Uniform.Space}

private theorem toComplex_B (d : Base ℝ) (i : Fin 4) :
    (d.B i : ℂ) = d.toComplex.B i := by
  fin_cases i <;> simp [Base.toComplex, Base.B, unmix, mix, J, Tilt.F, Base.e]

theorem matched_jet (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0)
    (ht : t ∈ Icc (-L) L) :
    MatchedJet (fun s => (Clock.matched L A R s).toComplex) t := by
  let u := Clock.inverse L R t
  let B := fun s => (Clock.matched L A R s).toComplex
  have hu : u ∈ Clock.source L := h.inverse_mem ht
  have hu' : u ∈ Clock.window L := Ioo_subset_Icc_self hu
  have he : ∀ s ∈ Clock.window L, |(A s).e| < 1 :=
    fun s h' => (h.tilt s h').trans_lt (by linarith [h.small_error])
  have hi := h.inverse_deriv ht
  have hscale : ((Uniform.clock (A u) (Real.exp (-t)) : ℝ) : ℂ) = scale B t := by
    simp [scale, B, Clock.matched, u, Uniform.clock, Base.toComplex, Base.logRate, Base.e]
  have hc : (A u).c ≠ 0 := (h.c_pos hu').ne'
  have htlt : 1 - (A u).e ^ 2 ≠ 0 := (show 0 < 1 - (A u).e ^ 2 by
    linarith [h.regular hu']).ne'
  have hco := hs.constraint_zero h.length he hC u hu'
  have hz := hs.vi_zero h.length he hZ u hu'
  change MatchedJet B t
  refine ⟨?_, ?_, ?_, ?_, (A u).toComplex_tilt htlt, Complex.ofReal_ne_zero.mpr hc, ?_, ?_⟩
  · intro i
    have d := hasDerivAt_pi.mp (hs.dU u hu (he u hu')) i
    apply ((d.scomp t hi).ofReal_comp).congr_deriv
    change ((Uniform.clock (A u) (Real.exp (-t)) * (A u).B i : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, hscale, toComplex_B]
    rfl
  · rw [show (fun s => (B s).e) = fun s => ((A (Clock.inverse L R s)).e : ℂ) by
        funext s
        simp [B, Clock.matched, Base.toComplex, Base.e]]
    apply (((hs.de u hu (he u hu')).scomp t hi).ofReal_comp).congr_deriv
    change ((Uniform.clock (A u) (Real.exp (-t)) * ((A u).lam * (A u).e) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, hscale]
    simp [B, u, Clock.matched, Base.toComplex, Base.e, Base.lam]
  · apply (((hs.dc u hu (he u hu')).scomp t hi).ofReal_comp).congr_deriv
    change ((Uniform.clock (A u) (Real.exp (-t)) * ((A u).lam * (A u).c) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, hscale]
    simp [B, u, Clock.matched, Base.toComplex, Base.lam]
  · apply (((hs.dN u hu (he u hu')).scomp t hi).ofReal_comp).congr_deriv
    change ((Uniform.clock (A u) (Real.exp (-t)) * (2 * (A u).N * (A u).M) : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul, hscale]
    simp [B, u, Clock.matched, Base.toComplex, Base.M, dot]
  · change (A u).toComplex.constraint = 0
    rw [Base.toComplex_constraint, hco, Complex.ofReal_zero]
  · simpa [B, Clock.matched, u, Base.toComplex, Base.e] using congrArg Complex.ofReal hz

/-- A normalized transfer preserves both constraints on any subinterval
of the matched observation window. -/
theorem preserves_on (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) (hk : κ ≠ 0)
    (hab : Icc a b ⊆ Icc (-L) L)
    (hP : IsTransfer (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ) P a b)
    (hv : (Clock.matched L A R a).toComplex.Admissible (freq κ) (Uniform.pack.symm v))
    (ht : t ∈ Icc a b) :
    (Clock.matched L A R t).toComplex.Admissible (freq κ) (Uniform.pack.symm (P t v)) := by
  let B := fun s => (Clock.matched L A R s).toComplex
  let x := fun s => Uniform.pack.symm (P s v)
  let unpack := Uniform.pack.symm.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  have hw : freq κ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hk) Complex.I_ne_zero
  have hB : ∀ s ∈ Icc a b, MatchedJet B s :=
    fun s h' => matched_jet hs h hC hZ (hab h')
  have hd : ∀ s ∈ Ico a b, (B s).denom (freq κ) ≠ 0 :=
    fun s _ => (Clock.matched L A R s).denom_ne κ hk
  have hx : ContinuousOn x (Icc a b) :=
    unpack.continuous.comp_continuousOn (hP.solves v).cont
  have dx : ∀ s ∈ Ico a b,
      HasDerivWithinAt x ((B s).augMatched (freq κ) (Real.exp (-s)) (x s)) (Ici s) s := by
    intro s h'
    apply (unpack.hasFDerivAt.comp_hasDerivWithinAt s ((hP.solves v).deriv s h')).congr_deriv
    change Uniform.pack.symm
      (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ s (P s v)) = _
    have H := Uniform.full_apply (Clock.matched L A R) (fun s => Real.exp (-s)) κ s (x s)
    rw [show Uniform.pack (x s) = P s v from Uniform.pack.apply_symm_apply _] at H
    rw [H, Uniform.pack.symm_apply_apply]
  have hi : (B a).Admissible (freq κ) (x a) := by
    simpa [B, x, hP.initial] using hv
  exact admissible_path hw hB hd hx dx hi t ht

theorem preserves (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) (hk : κ ≠ 0)
    (hP : IsTransfer (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ) P (-L) L)
    (hv : (Clock.matched L A R (-L)).toComplex.Admissible (freq κ) (Uniform.pack.symm v))
    (ht : t ∈ Icc (-L) L) :
    (Clock.matched L A R t).toComplex.Admissible (freq κ) (Uniform.pack.symm (P t v)) :=
  preserves_on hs h hC hZ hk Subset.rfl hP hv ht

/-- The output is the augmentation of a constrained canonical lift at
every matched time. Chart regularity is only needed at the incoming cut. -/
theorem canonical_output (m : ℝ) (i : Frame) (u : Coeff)
    (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) (hk : κ ≠ 0)
    (hP : IsTransfer (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ) P (-L) L)
    (hp : (Clock.matched L A R (-L)).toComplex.pivot ≠ 0)
    (ht : t ∈ Icc (-L) L) :
    let d := (Clock.matched L A R t).toComplex
    let x := Uniform.pack.symm (P t (enter m κ (Clock.matched L A R (-L)) i u))
    let y := d.lift (freq κ) x.1
    d.lin (freq κ) y = 0 ∧ d.augment (freq κ) y = x ∧ d.Admissible (freq κ) x := by
  have hc : (Clock.matched L A R t).c ≠ 0 :=
    (h.c_pos (Ioo_subset_Icc_self (h.inverse_mem ht))).ne'
  have hv := preserves hs h hC hZ hk hP (enter_admissible m κ _ i u hp) ht
  exact ⟨(Clock.matched L A R t).toComplex.lin_lift _
    ((Clock.matched L A R t).coeff_ne κ hk hc) _, augment_lift hk hc hv, hv⟩

theorem retrieve_enter (hi : Bool) (m : ℝ) (i : Frame) (u : Coeff)
    (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) (hk : κ ≠ 0)
    (hP : IsTransfer (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ) P (-L) L)
    (hp : (Clock.matched L A R (-L)).toComplex.pivot ≠ 0)
    (ht : t ∈ Icc (-L) L) :
    retrieve hi (Clock.matched L A R t) κ (P t (enter m κ (Clock.matched L A R (-L)) i u)) =
      Uniform.pack.symm (P t (enter m κ (Clock.matched L A R (-L)) i u)) := by
  cases hi
  · rfl
  · exact (canonical_output m i u hs h hC hZ hk hP hp ht).2.1

/-- Both frequency extensions give the physical readout of the very same
augmented solution. The output frame is arbitrary. -/
theorem send_eq (hi : Bool) (m : ℝ) (i o : Frame) (u : Coeff)
    (hs : Clock.Evolution L A) (h : Clock.Data L ε A R)
    (hC : (A 0).constraint = 0)
    (hZ : (A 0).U 2 + (A 0).e * ((A 0).U 0 + 4) = 0) (hk : κ ≠ 0)
    (hP : IsTransfer (Uniform.full (Clock.matched L A R) (fun s => Real.exp (-s)) κ) P (-L) L)
    (hp : (Clock.matched L A R (-L)).toComplex.pivot ≠ 0)
    (ht : t ∈ Icc (-L) L) :
    send hi m κ (Clock.matched L A R (-L)) (Clock.matched L A R t) i o (P t) u =
      coefficients m o ((Clock.matched L A R t).toComplex.coords
        (Uniform.pack.symm (P t (enter m κ (Clock.matched L A R (-L)) i u)))) := by
  rw [send, leave, retrieve_enter hi m i u hs h hC hZ hk hP hp ht]

end Transition.Passage
