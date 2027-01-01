module
public import Transition.PassageEstimate
public import Transition.PassagePreserve

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set InteriorSeed
open scoped Matrix Real Topology

/-! A physical propagator for the normalized constrained equations.
The projected and direct extensions agree on every incoming solution.
The reference-basis boundary conditions are not assumed as data on
the perturbed background. -/

variable {m L η ε κ : ℝ} {b : ℝ → Frame} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

def Propagates (κ L : ℝ) (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) : Prop :=
  IsTransfer (Uniform.full B (fun t => Real.exp (-t)) κ) P (-L) L

structure Physical (m κ L ε : ℝ) (b : ℝ → Frame)
    (B : ℝ → Base ℝ) (P : ℝ → Uniform.Op) : Prop where
  solves : Propagates κ L B P
  unique : ∀ Q, Propagates κ L B Q → EqOn P Q (Icc (-L) L)
  entry : Pivots (B (-L))
  exit : Pivots (B L)
  constrained : ∀ v : Uniform.Space,
    (B (-L)).toComplex.Admissible (freq κ) (Uniform.pack.symm v) →
    ∀ t ∈ Icc (-L) L, (B t).toComplex.Admissible (freq κ) (Uniform.pack.symm (P t v))
  direct : ∀ (hi : Bool) (i o : Frame) (u : Coeff),
    send hi m κ (B (-L)) (B L) i o (P L) u = send false m κ (B (-L)) (B L) i o (P L) u
  comparison : Measured m κ L ε b (B (-L)) (B L) (P L)

theorem physical_of_measured {P : ℝ → Uniform.Op}
    (hs : Clock.Evolution L A) (hr : Interior.RegularWindow L A)
    (h : Clock.Close m m L η A R) (he : Clock.error m L η ≤ 1/2) (hk : 0 < κ)
    (hP : Propagates κ L (Clock.matched L A R) P)
    (hi : Pivots (Clock.matched L A R (-L))) (ho : Pivots (Clock.matched L A R L))
    (hb : Measured m κ L ε b (Clock.matched L A R (-L)) (Clock.matched L A R L) (P L)) :
    Physical m κ L ε b (Clock.matched L A R) P := by
  obtain ⟨_,_,_,hc,hz⟩ := hr 0 h.zero_mem
  have huv := Uniform.matched_continuous hs h he hk.ne'
  have ht := right_mem_Icc.mpr (neg_le_self h.length)
  have hc' : (Clock.matched L A R L).c ≠ 0 :=
    (h.c_pos (Ioo_subset_Icc_self (h.inverse_mem ht))).ne'
  refine ⟨hP,fun _ hQ => IsTransfer.eqOn hP hQ huv,hi,ho,?_,?_,hb⟩
  · intro v hv t H
    exact preserves hs h.toData hc hz hk.ne' hP hv H
  · intro branch i o u
    have H := preserves hs h.toData hc hz hk.ne' hP
      (enter_admissible m κ _ i u hi.2) ht
    rw [send,leave,retrieve_eq branch hk.ne' hc' H]
    rfl

/-- Every window has a single matched clock for the entire continuum
of frequencies. In particular P exists and is not an implicit premise. -/
structure Window (m L ε : ℝ) (b : ℝ → Frame) (q : VI)
    (A : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop where
  center : Visit m q A
  twist : q.twist 1 1 1 ≠ 0
  regular : Interior.RegularWindow L A
  evolution : Clock.Evolution L A
  group : ∀ t ∈ Clock.window L, (A t).h = q.a / dRef m
  radius : ∃ η ≥ 0, Clock.Close m m L η A R ∧ Clock.error m L η ≤ 1/2
  waves : ∀ κ : ℝ, 0 < κ → ∃ P, Physical m κ L ε b (Clock.matched L A R) P

theorem window_radius (hb : Joint.Basis m b) (hε : 0 < ε) (hL : 0 ≤ L)
    (hp : Prepared m L ε b) :
    ∃ δ > 0, ∀ {q : VI} {A : ℝ → Base ℝ} {R : ℝ → ℝ} {η : ℝ},
      Visit m q A → Clock.Evolution L A → η ≤ δ → Clock.Close m m L η A R →
      Clock.error m L η ≤ 1/2 → Window m L ε b q A R := by
  obtain ⟨δ,hδ,H⟩ := prepared_radius hb hε hL hp
  refine ⟨δ,hδ,?_⟩
  intro q A R η hv he hη hc herr
  have hr := hv.regular hL he hc
  refine ⟨hv,hv.twist_ne,hr,he,hv.fixed hL he hr,⟨η,hc.nonneg,hc,herr⟩,?_⟩
  intro κ hk
  obtain ⟨P,hP⟩ := exists_transfer (neg_le_self hL) (Uniform.matched_continuous he hc herr hk.ne')
  obtain ⟨Q,hQ⟩ := exists_transfer (neg_le_self hL) (Uniform.model_continuous m κ _)
  let x : Trial := ⟨η,κ,A,R,P,Q⟩
  obtain ⟨hi,ho,hw⟩ := H x ⟨hk,hc,herr,hP,hQ⟩ hη
  exact ⟨P,physical_of_measured he hr hc herr hk hP hi ho hw⟩

end Transition.Passage
