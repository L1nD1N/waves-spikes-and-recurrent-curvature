module

public import Transition.ArealIW
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Areal

open Real Set Filter Fields
open scoped Topology

/-! # From actual fields to the IW jet equations and back

All function derivatives in the log-area chart here are Fréchet partials.
The auxiliary variables X,Y,Z,W are identified with the derivatives of
P and Q by the chart hypotheses. Neither the momentum nor a wave equation
is a chart assumption. The twist is nonzero and either sign is allowed. -/

variable {u : Fields} {Ω : Set Point} {P Q G H : Scalar} {p : Point} {K : ℝ}

theorem differentiableAt_D {f : Scalar} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (D f) p :=
  ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem differentiableAt_dx {f : Scalar} (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (dx f) p :=
  ((hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const _)

theorem hasD_of_eqOn {f g : Scalar} {b : ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (he : EqOn f g Ω) (hg : HasD g b p) : HasD f b p := by
  apply hg.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t => (t, p.2)) p.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact (ht.eventually (hΩ.eventually_mem hp)).mono fun _ hy => he hy

def betaField (u : Fields) (K : ℝ) (p : Point) := u.μ p - log |K| - p.1

def jet (u : Fields) (P Q G H : Scalar) (K : ℝ) (p : Point) : LogJet where
  s := p.1
  c := u.c p
  cs := D u.c p
  cx := dx u.c p
  β := betaField u K p
  βs := D (betaField u K) p
  βx := dx (betaField u K) p
  P := P p
  Ps := D P p
  Px := dx P p
  Pss := D (D P) p
  Pxx := dx (dx P) p
  Q := Q p
  Qs := D Q p
  Qx := dx Q p
  Qss := D (D Q) p
  Qxx := dx (dx Q) p
  Gs := D G p
  Hs := D H p
  K := K

structure Chart (u : Fields) (P Q : Scalar) (Ω : Set Point) : Prop where
  isOpen : IsOpen Ω
  positive : ∀ p ∈ Ω, 0 < u.c p
  smooth : ∀ p ∈ Ω, ContDiffAt ℝ 2 u.μ p
  diffc : ∀ p ∈ Ω, DifferentiableAt ℝ u.c p
  diffX : ∀ p ∈ Ω, DifferentiableAt ℝ u.X p
  diffY : ∀ p ∈ Ω, DifferentiableAt ℝ u.Y p
  diffZ : ∀ p ∈ Ω, DifferentiableAt ℝ u.Z p
  diffW : ∀ p ∈ Ω, DifferentiableAt ℝ u.W p
  lift : Reconstructs u Ω P Q
  spatialP : EqOn u.Z (E u.c P) Ω
  spatialQ : EqOn u.W (fun p => exp (P p) * E u.c Q p) Ω

namespace Chart

variable (h : Chart u P Q Ω) (hp : p ∈ Ω)
include h hp

theorem D_beta : D (betaField u K) p = D u.μ p - 1 := by
  have hμ := (h.smooth p hp).differentiableAt two_ne_zero
  have hb : DifferentiableAt ℝ (betaField u K) p :=
    (hμ.sub_const _).sub differentiableAt_fst
  exact (hasD hb).unique (((hasD hμ).sub_const _).fun_sub (hasDerivAt_id' p.1))

theorem dx_beta : dx (betaField u K) p = dx u.μ p := by
  have hμ := (h.smooth p hp).differentiableAt two_ne_zero
  have hb : DifferentiableAt ℝ (betaField u K) p :=
    (hμ.sub_const _).sub differentiableAt_fst
  exact (hasX hb).unique (((hasX hμ).sub_const _).sub_const _)

theorem Y_eq : u.Y p = exp (P p) * D Q p := by
  rw [h.lift.dQ hp]
  change u.Y p = exp (P p) * (exp (-P p) * u.Y p)
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

theorem DX_eq : (jet u P Q G H K p).DX = D u.X p := by
  have hd := hasD_of_eqOn h.isOpen hp h.lift.dP ((hasD (h.diffX p hp)).add_const 1)
  exact (hasD (differentiableAt_D (h.lift.smoothP p hp))).unique hd

theorem DY_eq : (jet u P Q G H K p).DY = D u.Y p := by
  have he : EqOn u.Y (fun t => exp (P t) * D Q t) Ω := fun _ hq => h.Y_eq hq
  have hP := hasD ((h.lift.smoothP p hp).differentiableAt two_ne_zero)
  have hQ := hasD (differentiableAt_D (h.lift.smoothQ p hp))
  have hd := hasD_of_eqOn h.isOpen hp he (hP.exp.fun_mul hQ)
  rw [(hasD (h.diffY p hp)).unique hd]
  simp only [jet, LogJet.DY]
  ring

theorem EZ_eq : (jet u P Q G H K p).EZ = E u.c u.Z p := by
  have hc := hasX (h.diffc p hp)
  have hP := hasX (differentiableAt_dx (h.lift.smoothP p hp))
  have he := hasX_of_eqOn h.isOpen hp h.spatialP (hc.fun_mul hP)
  rw [E, (hasX (h.diffZ p hp)).unique he]
  rfl

theorem EW_eq : (jet u P Q G H K p).EW = E u.c u.W p := by
  have hc := hasX (h.diffc p hp)
  have hP := hasX ((h.lift.smoothP p hp).differentiableAt two_ne_zero)
  have hQ := hasX (differentiableAt_dx (h.lift.smoothQ p hp))
  have he := hasX_of_eqOn h.isOpen hp h.spatialQ (hP.exp.fun_mul (hc.fun_mul hQ))
  rw [E, (hasX (h.diffW p hp)).unique he]
  rfl

theorem X_eq : (jet u P Q G H K p).X = u.X p := by
  change D P p - 1 = u.X p
  rw [h.lift.dP hp]
  exact add_sub_cancel_right _ _

theorem jet_Y : (jet u P Q G H K p).Y = u.Y p := (h.Y_eq hp).symm

theorem Z_eq : (jet u P Q G H K p).Z = u.Z p := (h.spatialP hp).symm

theorem W_eq : (jet u P Q G H K p).W = u.W p := (h.spatialQ hp).symm

omit h hp in
theorem N_eq (hK : K ≠ 0) : (jet u P Q G H K p).N = u.N p := by
  rw [LogJet.N_eq _ hK]
  simp only [jet, betaField, N]
  congr 1
  ring

theorem beta_eq (hK : K ≠ 0) :
    (jet u P Q G H K p).beta = D u.μ p - u.M p := by
  rw [LogJet.beta, h.X_eq hp, h.jet_Y hp, h.Z_eq hp, h.W_eq hp, N_eq hK]
  simp [M, U, Tilt.dot, jet, h.D_beta hp]
  ring

theorem momentum_eq :
    (jet u P Q G H K p).momentum = u.momentum p := by
  rw [LogJet.momentum, h.X_eq hp, h.jet_Y hp, h.Z_eq hp, h.W_eq hp, u.momentum_eq]
  simp only [jet, h.dx_beta hp, E]

theorem waveP_eq (hK : K ≠ 0) :
    (jet u P Q G H K p).waveP = D u.X p - u.rate p 0 := by
  rw [LogJet.waveP, h.DX_eq hp, h.EZ_eq hp, N_eq hK, h.X_eq hp, h.jet_Y hp, h.W_eq hp]
  simp [rate, Tilt.J, Tilt.F, U, EU]
  ring

theorem waveQ_eq (hK : K ≠ 0) :
    (jet u P Q G H K p).waveQ = D u.Y p - u.rate p 1 := by
  rw [LogJet.waveQ, h.DY_eq hp, h.EW_eq hp, N_eq hK, h.X_eq hp,
    h.jet_Y hp, h.Z_eq hp, h.W_eq hp]
  simp [rate, Tilt.J, Tilt.F, U, EU]
  ring

/-- The spatial variables have the asserted time rates once the speed
and two shape time equations hold. -/
theorem Z_rate (hc : HasD u.c (u.lam p * u.c p) p) :
    HasD u.Z (u.rate p 2) p := by
  have hx := hasX_of_eqOn h.isOpen hp h.lift.dP ((hasX (h.diffX p hp)).add_const 1)
  have he := commutator_of_rate (h.lift.smoothP p hp) hc hx
  apply (hasD_of_eqOn h.isOpen hp h.spatialP he).congr_deriv
  simp [rate, Tilt.F, Tilt.J, U, EU, lam, h.spatialP hp, E]

theorem W_rate (hc : HasD u.c (u.lam p * u.c p) p) :
    HasD u.W (u.rate p 3) p := by
  have hxP := hasX ((h.lift.smoothP p hp).differentiableAt two_ne_zero)
  have hx := hasX_of_eqOn h.isOpen hp h.lift.dQ
    (hxP.neg.exp.fun_mul (hasX (h.diffY p hp)))
  have he := commutator_of_rate (h.lift.smoothQ p hp) hc hx
  have hd := (h.lift.hasD_P hp).exp.fun_mul he
  apply (hasD_of_eqOn h.isOpen hp h.spatialQ hd).congr_deriv
  have hex : exp (P p) * exp (-P p) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hw : u.W p = exp (P p)*E u.c Q p := h.spatialQ hp
  simp [rate, Tilt.F, Tilt.J, U, EU, lam, h.spatialP hp, hw, E]
  linear_combination u.c p * (dx u.Y p - dx P p * u.Y p) * hex

end Chart

/-- The Isenberg–Weaver sign convention for H after D = -R ∂R. -/
def shiftRate (u : Fields) (K : ℝ) (p : Point) :=
  -(exp (2 * betaField u K p) * K / (u.c p * exp (-p.1)))

def ReducedAt (u : Fields) (Q G H : Scalar) (K : ℝ) (p : Point) : Prop :=
  D u.μ p = u.M p ∧ u.momentum p = 0 ∧ D u.c p = u.lam p * u.c p ∧
  D u.X p = u.rate p 0 ∧ D u.Y p = u.rate p 1 ∧
  D G p = -(Q p * D H p) ∧ D H p = shiftRate u K p

theorem Chart.reduced_iff (h : Chart u P Q Ω) (hp : p ∈ Ω) (hK : K ≠ 0) :
    (jet u P Q G H K p).iw.Vacuum ↔ ReducedAt u Q G H K p := by
  rw [LogJet.vacuum_iff _ (h.positive _ hp), LogJet.Normalized, h.beta_eq hp hK,
    h.momentum_eq hp, LogJet.speed, Chart.N_eq hK, h.waveP_eq hp hK, h.waveQ_eq hp hK,
    LogJet.shiftG, LogJet.shiftH]
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, jet, LogJet.R, ReducedAt, lam, shiftRate]

/-- The two remaining connection equations, with their actual time derivatives. -/
structure Shifts (u : Fields) (Q G H : Scalar) (K : ℝ) (Ω : Set Point) : Prop where
  dH : ∀ p ∈ Ω, HasD H (shiftRate u K p) p
  dG : ∀ p ∈ Ω, HasD G (-(Q p * shiftRate u K p)) p

/-- On the nonzero-twist chart the seven IW equations are equivalent to
first-order evolution, momentum and the two connection quadratures. -/
theorem Chart.vacuum_iff (h : Chart u P Q Ω) (hK : K ≠ 0)
    (hG : ∀ p ∈ Ω, DifferentiableAt ℝ G p) (hH : ∀ p ∈ Ω, DifferentiableAt ℝ H p) :
    (∀ p ∈ Ω, (jet u P Q G H K p).iw.Vacuum) ↔
      Evolves u Ω ∧ (∀ p ∈ Ω, u.momentum p = 0) ∧ Shifts u Q G H K Ω := by
  constructor
  · intro hv
    have hr : ∀ p ∈ Ω, ReducedAt u Q G H K p :=
      fun p hp => (h.reduced_iff hp hK).mp (hv p hp)
    have hc : ∀ p ∈ Ω, HasD u.c (u.lam p * u.c p) p :=
      fun p hp => (hasD (h.diffc p hp)).congr_deriv (hr p hp).2.2.1
    have he : Evolves u Ω := {
      isOpen := h.isOpen
      positive := h.positive
      smooth := h.smooth
      diffX := h.diffX
      diffY := h.diffY
      diffZ := h.diffZ
      diffW := h.diffW
      dμ := fun p hp => (hr p hp).1
      dc := hc
      dX := fun p hp => (hasD (h.diffX p hp)).congr_deriv (hr p hp).2.2.2.1
      dY := fun p hp => (hasD (h.diffY p hp)).congr_deriv (hr p hp).2.2.2.2.1
      dZ := fun p hp => h.Z_rate hp (hc p hp)
      dW := fun p hp => h.W_rate hp (hc p hp)
    }
    refine ⟨he, fun p hp => (hr p hp).2.1, ?_, ?_⟩
    · exact fun p hp => (hasD (hH p hp)).congr_deriv (hr p hp).2.2.2.2.2.2
    · intro p hp
      obtain ⟨_, _, _, _, _, hg, hh⟩ := hr p hp
      rw [hh] at hg
      exact (hasD (hG p hp)).congr_deriv hg
  · rintro ⟨he, hm, hs⟩ p hp
    apply (h.reduced_iff hp hK).mpr
    have hh := (hasD (hH p hp)).unique (hs.dH p hp)
    refine ⟨he.dμ hp, hm p hp, (hasD (h.diffc p hp)).unique (he.dc p hp),
      (hasD (h.diffX p hp)).unique (he.dX p hp),
      (hasD (h.diffY p hp)).unique (he.dY p hp), ?_, hh⟩
    rw [hh]
    exact (hasD (hG p hp)).unique (hs.dG p hp)

/-- Every event has an initial anchor on a vertical segment inside the domain.
This admits an initial spacelike graph as well as a constant-area slice. -/
def Anchored (u : Fields) (P Q : Scalar) (Ω : Set Point) : Prop :=
  ∀ p ∈ Ω, ∃ a b t₀ : ℝ, p.1 ∈ Icc a b ∧ t₀ ∈ Icc a b ∧
    (∀ t ∈ Icc a b, (t,p.2) ∈ Ω) ∧ ConstraintsAt u P Q (t₀,p.2)

/-- The initial constraints suffice for the complete IW system on a given
smooth local development. No spatial constraints are assumed off the anchors. -/
theorem vacuum_of_initial_constraints (he : Evolves u Ω) (hr : Reconstructs u Ω P Q)
    (hK : K ≠ 0) (hs : Shifts u Q G H K Ω) (hi : Anchored u P Q Ω)
    (hc : ∀ p ∈ Ω, DifferentiableAt ℝ u.c p)
    (hG : ∀ p ∈ Ω, DifferentiableAt ℝ G p) (hH : ∀ p ∈ Ω, DifferentiableAt ℝ H p) :
    ∀ p ∈ Ω, (jet u P Q G H K p).iw.Vacuum := by
  have hall : ∀ p ∈ Ω, ConstraintsAt u P Q p := by
    intro p hp
    obtain ⟨a, b, t₀, ht, h₀, hΩ, hi₀⟩ := hi p hp
    exact constraints_propagate he hr h₀ hΩ hi₀ p.1 ht
  have chart : Chart u P Q Ω :=
    ⟨he.isOpen, he.positive, he.smooth, hc, he.diffX, he.diffY, he.diffZ, he.diffW,
      hr, fun p hp => (hall p hp).spatialP, fun p hp => (hall p hp).spatialQ⟩
  exact (chart.vacuum_iff hK hG hH).mpr ⟨he, fun p hp => (hall p hp).momentum, hs⟩

end Transition.Areal

