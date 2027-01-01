module

public import Transition.TiltBase
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Areal
open Real Set Filter
open scoped Topology

/-! # Local areal fields in logarithmic time

The domain is an open subset of the (s, θ) plane. We use D = ∂s and
E = c ∂θ. In the nonzero-twist Isenberg–Weaver convention,
s = -log R, P = 2U + s, Q = A, c = R √α and μ = log |K| + β + s.
No global orbit quotient is needed. The evolution assumptions below
exclude the momentum and spatial reconstruction constraints. -/

abbrev Point := ℝ × ℝ
abbrev Scalar := Point → ℝ

def D (f : Scalar) (p : Point) := fderiv ℝ f p (1, 0)
def dx (f : Scalar) (p : Point) := fderiv ℝ f p (0, 1)
def E (c f : Scalar) (p : Point) := c p * dx f p

abbrev HasD (f : Scalar) (v : ℝ) (p : Point) :=
  HasDerivAt (fun t => f (t, p.2)) v p.1
abbrev HasX (f : Scalar) (v : ℝ) (p : Point) :=
  HasDerivAt (fun x => f (p.1, x)) v p.2

variable {p : Point} {f c : Scalar}

theorem hasD (hf : DifferentiableAt ℝ f p) : HasD f (D f p) p :=
  hf.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))

theorem hasX (hf : DifferentiableAt ℝ f p) : HasX f (dx f p) p :=
  hf.hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const _ p.1).prodMk (hasDerivAt_id' p.2))

private theorem hessianD (hf : ContDiffAt ℝ 2 f p) :
    DifferentiableAt ℝ (fderiv ℝ f) p :=
  (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero

/-- Schwarz symmetry for the two actual partials on coordinate lines. -/
theorem mixed (hf : ContDiffAt ℝ 2 f p) :
    HasD (dx f) (dx (D f) p) p := by
  have hd := hessianD hf
  apply (hasD (f := dx f) (hd.clm_apply (differentiableAt_const _))).congr_deriv
  unfold D dx
  rw [fderiv_clm_apply hd (differentiableAt_const _),
      fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using hf.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- The noncommutation term comes from the time derivative of c. -/
theorem commutator {a : ℝ} (hf : ContDiffAt ℝ 2 f p)
    (hc : HasD c (a * c p) p) :
    HasD (E c f) (E c (D f) p + a * E c f p) p := by
  apply (hc.fun_mul (mixed hf)).congr_deriv
  simp only [E]
  ring

/-- Differentiate the evolution law in space, then include the commutator. -/
theorem commutator_of_rate {a b : ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hc : HasD c (a * c p) p)
    (h : HasX (D f) b p) :
    HasD (E c f) (c p * b + a * E c f p) p := by
  have h' := hasX (f := D f) ((hessianD hf).clm_apply (differentiableAt_const _))
  rw [← h'.unique h]
  exact commutator hf hc

variable {Ω : Set Point}

/-- A local equation on the open domain can be differentiated on a spatial line. -/
theorem hasX_of_eqOn {g : Scalar} {b : ℝ} (hΩ : IsOpen Ω) (hp : p ∈ Ω)
    (he : EqOn f g Ω) (hg : HasX g b p) : HasX f b p := by
  apply hg.congr_of_eventuallyEq
  have ht : ContinuousAt (fun x => (p.1, x)) p.2 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact (ht.eventually (hΩ.eventually_mem hp)).mono fun _ hy => he hy

structure Fields where
  X : Scalar
  Y : Scalar
  Z : Scalar
  W : Scalar
  c : Scalar
  μ : Scalar

namespace Fields

variable (u : Fields)

def U (p : Point) : Tilt.Vec ℝ := ![u.X p, u.Y p, u.Z p, u.W p]
def EU (p : Point) : Tilt.Vec ℝ :=
  ![E u.c u.X p, E u.c u.Y p, E u.c u.Z p, E u.c u.W p]
def N (p : Point) := exp (2 * u.μ p)
def lam (p : Point) := u.N p / 2 - 1
def M (p : Point) := 1 - Tilt.dot (u.U p) (u.U p) / 4 + u.N p / 4
def rate (p : Point) := Tilt.J (u.EU p) + Tilt.F (u.U p) (u.N p)
def momentum (p : Point) := E u.c u.μ p + Tilt.dot (u.U p) (Tilt.J (u.U p)) / 4

theorem momentum_eq (p : Point) :
    u.momentum p = E u.c u.μ p + (u.X p * u.Z p + u.Y p * u.W p) / 2 := by
  simp [momentum, Tilt.dot, Tilt.J, U]
  ring

end Fields

/-- Smooth local first-order evolution independent of the constraints. -/
structure Evolves (u : Fields) (Ω : Set Point) : Prop where
  isOpen : IsOpen Ω
  positive : ∀ p ∈ Ω, 0 < u.c p
  smooth : ∀ p ∈ Ω, ContDiffAt ℝ 2 u.μ p
  diffX : ∀ p ∈ Ω, DifferentiableAt ℝ u.X p
  diffY : ∀ p ∈ Ω, DifferentiableAt ℝ u.Y p
  diffZ : ∀ p ∈ Ω, DifferentiableAt ℝ u.Z p
  diffW : ∀ p ∈ Ω, DifferentiableAt ℝ u.W p
  dμ : EqOn (D u.μ) u.M Ω
  dc : ∀ p ∈ Ω, HasD u.c (u.lam p * u.c p) p
  dX : ∀ p ∈ Ω, HasD u.X (u.rate p 0) p
  dY : ∀ p ∈ Ω, HasD u.Y (u.rate p 1) p
  dZ : ∀ p ∈ Ω, HasD u.Z (u.rate p 2) p
  dW : ∀ p ∈ Ω, HasD u.W (u.rate p 3) p

variable {u : Fields}

namespace Evolves

open Fields

theorem spatial_dμ (h : Evolves u Ω) (hp : p ∈ Ω) :
    HasX (D u.μ) ((u.N p * dx u.μ p -
      (u.X p * dx u.X p + u.Y p * dx u.Y p + u.Z p * dx u.Z p + u.W p * dx u.W p))/2) p := by
  have hX := hasX (h.diffX p hp)
  have hY := hasX (h.diffY p hp)
  have hZ := hasX (h.diffZ p hp)
  have hW := hasX (h.diffW p hp)
  have hμ := hasX ((h.smooth p hp).differentiableAt two_ne_zero)
  have hdot := (((hX.fun_mul hX).fun_add (hY.fun_mul hY)).fun_add
    (hZ.fun_mul hZ)).fun_add (hW.fun_mul hW)
  have hm := ((hdot.div_const 4).const_sub 1).fun_add (((hμ.const_mul 2).exp).div_const 4)
  apply hasX_of_eqOn h.isOpen hp h.dμ
  apply hm.congr_deriv
  unfold N
  ring

/-- The spatial derivative of μ is evolved by the PDE itself. No momentum
constraint, or vanishing spatial derivative of the fields, is assumed. -/
theorem momentum_rate (h : Evolves u Ω) (hp : p ∈ Ω) :
    HasD u.momentum ((u.N p - 1) * u.momentum p) p := by
  have hE := commutator_of_rate (h.smooth p hp) (h.dc p hp) (h.spatial_dμ hp)
  have hpair := ((h.dX p hp).fun_mul (h.dZ p hp)).fun_add
    ((h.dY p hp).fun_mul (h.dW p hp))
  have hd := hE.fun_add (hpair.div_const 2)
  rw [show u.momentum = fun q => E u.c u.μ q + (u.X q * u.Z q + u.Y q * u.W q) / 2
    from funext u.momentum_eq]
  apply hd.congr_deriv
  simp [rate, Tilt.F, Tilt.J, U, EU, E, lam]
  ring

end Evolves

/-- Only the two time quadratures are imposed on the orbit shapes. -/
structure Reconstructs (u : Fields) (Ω : Set Point) (P Q : Scalar) : Prop where
  smoothP : ∀ p ∈ Ω, ContDiffAt ℝ 2 P p
  smoothQ : ∀ p ∈ Ω, ContDiffAt ℝ 2 Q p
  dP : EqOn (D P) (fun p => u.X p + 1) Ω
  dQ : EqOn (D Q) (fun p => exp (-P p) * u.Y p) Ω

def defectP (u : Fields) (P : Scalar) (p : Point) := u.Z p - E u.c P p
def defectQ (u : Fields) (P Q : Scalar) (p : Point) :=
  u.W p - exp (P p) * E u.c Q p

variable {P Q : Scalar}

namespace Reconstructs

open Fields

theorem hasD_P (r : Reconstructs u Ω P Q) (hp : p ∈ Ω) :
    HasD P (u.X p + 1) p :=
  (hasD ((r.smoothP p hp).differentiableAt two_ne_zero)).congr_deriv (r.dP hp)

theorem hasD_Q (r : Reconstructs u Ω P Q) (hp : p ∈ Ω) :
    HasD Q (exp (-P p) * u.Y p) p :=
  (hasD ((r.smoothQ p hp).differentiableAt two_ne_zero)).congr_deriv (r.dQ hp)

theorem defectP_rate (r : Reconstructs u Ω P Q) (h : Evolves u Ω) (hp : p ∈ Ω) :
    HasD (defectP u P) (u.lam p * defectP u P p) p := by
  have hx := hasX_of_eqOn h.isOpen hp r.dP ((hasX (h.diffX p hp)).add_const 1)
  have he := commutator_of_rate (r.smoothP p hp) (h.dc p hp) hx
  apply ((h.dZ p hp).fun_sub he).congr_deriv
  simp [rate, Tilt.F, Tilt.J, U, EU, E, lam, defectP]
  ring

/-- The two reconstruction defects form a triangular homogeneous system. -/
theorem defectQ_rate (r : Reconstructs u Ω P Q) (h : Evolves u Ω) (hp : p ∈ Ω) :
    HasD (defectQ u P Q)
      ((u.N p/2 + u.X p) * defectQ u P Q p - u.Y p * defectP u P p) p := by
  have hxP := hasX ((r.smoothP p hp).differentiableAt two_ne_zero)
  have hx := hasX_of_eqOn h.isOpen hp r.dQ
    (hxP.neg.exp.fun_mul (hasX (h.diffY p hp)))
  have he := commutator_of_rate (r.smoothQ p hp) (h.dc p hp) hx
  apply ((h.dW p hp).fun_sub ((r.hasD_P hp).exp.fun_mul he)).congr_deriv
  have hex : exp (P p) * exp (-P p) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  simp [rate, Tilt.F, Tilt.J, U, EU, E, lam, defectP, defectQ]
  linear_combination u.c p * (dx P p * u.Y p - dx u.Y p) * hex

end Reconstructs

variable {a b x t₀ : ℝ}

/-- The factor method works at both endpoints and for an arbitrary anchor. -/
private theorem zero_on_line {f w ρ : Scalar} (ht₀ : t₀ ∈ Icc a b)
    (hf : ∀ t ∈ Icc a b, HasD f (ρ (t,x) * f (t,x)) (t,x))
    (hw : ∀ t ∈ Icc a b, HasD w (ρ (t,x) * w (t,x)) (t,x))
    (hpos : ∀ t ∈ Icc a b, 0 < w (t,x)) (h₀ : f (t₀,x) = 0) :
    ∀ t ∈ Icc a b, f (t,x) = 0 := by
  let g : ℝ → ℝ := fun t => f (t,x) / w (t,x)
  have hg : ∀ t ∈ Icc a b, HasDerivAt g 0 t := by
    intro t ht
    apply ((hf t ht).fun_div (hw t ht) (hpos t ht).ne').congr_deriv
    ring
  have hc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hc
    (fun t ht => (hg t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  have h0 : g t = 0 := by
    rw [he t ht, ← he t₀ ht₀]
    simp [g, h₀]
  exact (div_eq_zero_iff.mp h0).resolve_right (hpos t ht).ne'

/-- The factor for the momentum equation is exp(s)c². -/
theorem Evolves.momentum_zero (h : Evolves u Ω) (ht₀ : t₀ ∈ Icc a b)
    (hΩ : ∀ t ∈ Icc a b, (t,x) ∈ Ω) (h₀ : u.momentum (t₀,x) = 0) :
    ∀ t ∈ Icc a b, u.momentum (t,x) = 0 := by
  refine zero_on_line (ρ := fun p => u.N p - 1) (w := fun p => exp p.1 * (u.c p)^2)
    ht₀ (fun t ht => h.momentum_rate (hΩ t ht)) ?_ ?_ h₀
  · intro t ht
    apply ((hasDerivAt_exp t).fun_mul ((h.dc _ (hΩ t ht)).pow 2)).congr_deriv
    simp [Fields.lam]
    ring
  · intro t ht
    exact mul_pos (exp_pos _) (pow_pos (h.positive _ (hΩ t ht)) _)

theorem Reconstructs.defectP_zero (r : Reconstructs u Ω P Q) (h : Evolves u Ω)
    (ht₀ : t₀ ∈ Icc a b) (hΩ : ∀ t ∈ Icc a b, (t,x) ∈ Ω)
    (h₀ : defectP u P (t₀,x) = 0) :
    ∀ t ∈ Icc a b, defectP u P (t,x) = 0 :=
  zero_on_line (ρ := u.lam) (w := u.c) ht₀
    (fun t ht => r.defectP_rate h (hΩ t ht))
    (fun t ht => h.dc _ (hΩ t ht)) (fun t ht => h.positive _ (hΩ t ht)) h₀

/-- All three spatial constraints on the same initial line or graph. -/
structure ConstraintsAt (u : Fields) (P Q : Scalar) (p : Point) : Prop where
  momentum : u.momentum p = 0
  spatialP : u.Z p = E u.c P p
  spatialQ : u.W p = exp (P p) * E u.c Q p

/-- Propagate from any point on each vertical segment, in both time directions.
The graph anchor t₀ may be chosen separately for every x. -/
theorem constraints_propagate (h : Evolves u Ω) (r : Reconstructs u Ω P Q)
    (ht₀ : t₀ ∈ Icc a b) (hΩ : ∀ t ∈ Icc a b, (t,x) ∈ Ω)
    (h₀ : ConstraintsAt u P Q (t₀,x)) :
    ∀ t ∈ Icc a b, ConstraintsAt u P Q (t,x) := by
  have hp := r.defectP_zero h ht₀ hΩ (sub_eq_zero.mpr h₀.spatialP)
  have hq : ∀ t ∈ Icc a b, defectQ u P Q (t,x) = 0 := by
    refine zero_on_line (ρ := fun p => u.N p / 2 + u.X p)
      (w := fun p => exp (P p) * u.c p) ht₀ ?_ ?_ ?_ (sub_eq_zero.mpr h₀.spatialQ)
    · intro t ht
      simpa only [hp t ht, mul_zero, sub_zero] using r.defectQ_rate h (hΩ t ht)
    · intro t ht
      apply ((r.hasD_P (hΩ t ht)).exp.fun_mul (h.dc _ (hΩ t ht))).congr_deriv
      simp only [Fields.lam]
      ring
    · intro t ht
      exact mul_pos (exp_pos _) (h.positive _ (hΩ t ht))
  exact fun t ht => ⟨h.momentum_zero ht₀ hΩ h₀.momentum t ht,
    sub_eq_zero.mp (hp t ht), sub_eq_zero.mp (hq t ht)⟩

end Transition.Areal

