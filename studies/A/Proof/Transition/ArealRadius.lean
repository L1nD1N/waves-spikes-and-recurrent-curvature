module

public import Transition.ArealBridge
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Areal

open Real Set Filter
open scoped Topology

/-! # Area coordinate derivatives for the local vacuum equations

In this file D always denotes the first coordinate partial. On area-chart
functions it is therefore the derivative with respect to R. -/

variable {f : Scalar} {p q : Point}

def radius (p : Point) := exp (-p.1)
def areaPoint (p : Point) : Point := (radius p, p.2)
def logPoint (q : Point) : Point := (-log q.1, q.2)
def area (f : Scalar) (q : Point) := f (logPoint q)

theorem radius_pos (p : Point) : 0 < radius p := exp_pos _

@[simp] theorem log_area (p : Point) : logPoint (areaPoint p) = p := by
  simp [logPoint, areaPoint, radius]

@[simp] theorem area_log (hq : 0 < q.1) : areaPoint (logPoint q) = q := by
  simp [logPoint, areaPoint, radius, exp_log hq]

@[simp] theorem area_value (f : Scalar) (p : Point) : area f (areaPoint p) = f p := by
  simp [area]

theorem diff_logPoint (p : Point) : DifferentiableAt ℝ logPoint (areaPoint p) :=
  let h : DifferentiableAt ℝ (@Prod.fst ℝ ℝ) (areaPoint p) := differentiableAt_fst
  (h.log (by exact (radius_pos p).ne')).neg.prodMk differentiableAt_snd

theorem diff_area (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (area f) (areaPoint p) := by
  have ha : DifferentiableAt ℝ f (logPoint (areaPoint p)) := by rwa [log_area]
  exact ha.comp _ (diff_logPoint p)

theorem D_area (hf : DifferentiableAt ℝ f p) :
    D (area f) (areaPoint p) = - D f p / radius p := by
  have hd := (hasDerivAt_log (radius_pos p).ne').neg
  have ha : HasDerivAt (fun t => f (t,p.2)) (D f p) (-log (radius p)) := by
    simpa [radius] using hasD hf
  have hline := ha.comp (radius p) hd
  refine ((hasD (diff_area hf)).unique hline).trans ?_
  simp [div_eq_mul_inv]

theorem dx_area (hf : DifferentiableAt ℝ f p) :
    dx (area f) (areaPoint p) = dx f p := by
  apply (hasX (diff_area hf)).unique
  simpa only [area, areaPoint, logPoint, radius, log_exp, neg_neg] using hasX hf

theorem D_congr {g : Scalar} (he : f =ᶠ[𝓝 p] g) : D f p = D g p := by
  rw [D, D, he.fderiv_eq]

theorem dx_congr {g : Scalar} (he : f =ᶠ[𝓝 p] g) : dx f p = dx g p := by
  rw [dx, dx, he.fderiv_eq]

private theorem local_area (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 (areaPoint p), DifferentiableAt ℝ f (logPoint q) ∧ 0 < q.1 := by
  have h : ∀ᶠ q in 𝓝 (logPoint (areaPoint p)), DifferentiableAt ℝ f q := by
    rw [log_area]
    exact (hf.eventually (by simp)).mono fun _ ht => ht.differentiableAt two_ne_zero
  have hr : ∀ᶠ q in 𝓝 (areaPoint p), 0 < q.1 :=
    continuousAt_fst.eventually (lt_mem_nhds (radius_pos p))
  exact ((diff_logPoint p).continuousAt.eventually h).and hr

theorem dx_dx_area (hf : ContDiffAt ℝ 2 f p) :
    dx (dx (area f)) (areaPoint p) = dx (dx f) p := by
  rw [← dx_area (differentiableAt_dx hf)]
  apply dx_congr
  apply (local_area hf).mono
  intro q hq
  simpa only [area_log hq.2, area] using dx_area hq.1

theorem diff_radius (p : Point) : DifferentiableAt ℝ radius p :=
  differentiableAt_fst.neg.exp

theorem d_radius (p : Point) : HasD radius (-radius p) p := by
  apply (hasDerivAt_id' p.1).neg.exp.congr_deriv
  simp [radius]

theorem D_D_area (hf : ContDiffAt ℝ 2 f p) :
    D (D (area f)) (areaPoint p) = (D (D f) p + D f p) / (radius p)^2 := by
  let g : Scalar := fun z => -D f z / radius z
  have he : D (area f) =ᶠ[𝓝 (areaPoint p)] area g := by
    apply (local_area hf).mono
    intro q hq
    simpa only [area_log hq.2, area, g] using D_area hq.1
  have hg : DifferentiableAt ℝ g p := by
    simp only [g, div_eq_mul_inv]
    exact (differentiableAt_D hf).neg.mul ((diff_radius p).inv (radius_pos p).ne')
  have hr := radius_pos p
  have hd := ((hasD (differentiableAt_D hf)).neg.fun_div (d_radius p) hr.ne')
  rw [D_congr he, D_area hg, (hasD hg).unique hd]
  simp only [Pi.neg_apply]
  field_simp
  ring

def orbitU (P : Scalar) (p : Point) := (P p - p.1) / 2
def lapse (c : Scalar) (p : Point) := (c p / radius p)^2

variable {P Q c : Scalar}

theorem smooth_orbitU (hf : ContDiffAt ℝ 2 P p) :
    ContDiffAt ℝ 2 (orbitU P) p :=
  (hf.sub contDiffAt_fst).div_const _

theorem D_orbitU (hf : ContDiffAt ℝ 2 P p) :
    D (orbitU P) p = (D P p - 1) / 2 := by
  have hd := hasD (hf.differentiableAt two_ne_zero)
  exact (hasD ((smooth_orbitU hf).differentiableAt two_ne_zero)).unique
    ((hd.fun_sub (hasDerivAt_id' p.1)).div_const _)

theorem dx_orbitU (hf : ContDiffAt ℝ 2 P p) :
    dx (orbitU P) p = dx P p / 2 := by
  have hd := hasX (hf.differentiableAt two_ne_zero)
  exact (hasX ((smooth_orbitU hf).differentiableAt two_ne_zero)).unique
    ((hd.sub_const p.1).div_const _)

theorem DD_orbitU (hf : ContDiffAt ℝ 2 P p) :
    D (D (orbitU P)) p = D (D P) p / 2 := by
  have hd := ((hasD (differentiableAt_D hf)).sub_const 1).div_const 2
  apply (hasD (differentiableAt_D (smooth_orbitU hf))).unique
  apply hd.congr_of_eventuallyEq
  have ht : ContinuousAt (fun t => (t, p.2)) p.1 :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact (ht.eventually (hf.eventually (by simp))).mono fun _ hq => D_orbitU hq

theorem dxx_orbitU (hf : ContDiffAt ℝ 2 P p) :
    dx (dx (orbitU P)) p = dx (dx P) p / 2 := by
  have hd := (hasX (differentiableAt_dx hf)).div_const 2
  apply (hasX (differentiableAt_dx (smooth_orbitU hf))).unique
  apply hd.congr_of_eventuallyEq
  have ht : ContinuousAt (fun x => (p.1, x)) p.2 :=
    continuousAt_const.prodMk_nhds continuousAt_id
  exact (ht.eventually (hf.eventually (by simp))).mono fun _ hq => dx_orbitU hq

theorem diff_lapse (hc : DifferentiableAt ℝ c p) : DifferentiableAt ℝ (lapse c) p := by
  unfold lapse
  simp only [div_eq_mul_inv]
  exact (hc.mul ((diff_radius p).inv (radius_pos p).ne')).pow 2

theorem D_lapse (hc : DifferentiableAt ℝ c p) :
    D (lapse c) p = 2*c p*(D c p+c p)/(radius p)^2 := by
  have hr := radius_pos p
  apply (hasD (diff_lapse hc)).unique
  apply (((hasD hc).fun_div (d_radius p) hr.ne').pow 2).congr_deriv
  simp
  field_simp

theorem dx_lapse (hc : DifferentiableAt ℝ c p) :
    dx (lapse c) p = 2*c p*dx c p/(radius p)^2 := by
  apply (hasX (diff_lapse hc)).unique
  apply (((hasX hc).div_const (radius p)).pow 2).congr_deriv
  simp
  ring

variable {u : Fields} {G H : Scalar} {K : ℝ} {Ω : Set Point}

/-- All entries are functions of (R, θ) or their actual partials in those
coordinates. In particular α = a² and ∂R²U and ∂R²A are iterated derivatives. -/
def iwFields (u : Fields) (P Q G H : Scalar) (K : ℝ) (q : Point) : IWJet where
  R := q.1
  a := area (fun z => u.c z / radius z) q
  αR := D (area (lapse u.c)) q
  αx := dx (area (lapse u.c)) q
  β := area (betaField u K) q
  βR := D (area (betaField u K)) q
  βx := dx (area (betaField u K)) q
  U := area (orbitU P) q
  UR := D (area (orbitU P)) q
  Ux := dx (area (orbitU P)) q
  URR := D (D (area (orbitU P))) q
  Uxx := dx (dx (area (orbitU P))) q
  A := area Q q
  AR := D (area Q) q
  Ax := dx (area Q) q
  ARR := D (D (area Q)) q
  Axx := dx (dx (area Q)) q
  GR := D (area G) q
  HR := D (area H) q
  K := K

theorem iwFields_α :
    (iwFields u P Q G H K q).α = area (lapse u.c) q := rfl

theorem iwFields_positive (hc : 0 < u.c p) :
    0 < (iwFields u P Q G H K (areaPoint p)).a := by
  simp only [iwFields, area_value]
  exact div_pos hc (radius_pos p)

/-- The algebraic change of jet variables used for the residual equations
is the actual second-jet change under R = exp(-s). -/
theorem iwFields_eq (hμ : DifferentiableAt ℝ u.μ p)
    (hc : DifferentiableAt ℝ u.c p)
    (hP : ContDiffAt ℝ 2 P p) (hQ : ContDiffAt ℝ 2 Q p)
    (hG : DifferentiableAt ℝ G p) (hH : DifferentiableAt ℝ H p) :
    iwFields u P Q G H K (areaPoint p) = (jet u P Q G H K p).iw := by
  have hb : DifferentiableAt ℝ (betaField u K) p :=
    (hμ.sub_const _).sub differentiableAt_fst
  have hU := smooth_orbitU hP
  have hdU := hU.differentiableAt two_ne_zero
  have hdQ := hQ.differentiableAt two_ne_zero
  simp only [iwFields, area_value, D_area (diff_lapse hc), dx_area (diff_lapse hc),
    D_area hb, dx_area hb, D_area hdU, dx_area hdU, D_D_area hU, dx_dx_area hU,
    D_area hdQ, dx_area hdQ, D_D_area hQ, dx_dx_area hQ, D_area hG, D_area hH,
    D_lapse hc, dx_lapse hc, D_orbitU hP, dx_orbitU hP, DD_orbitU hP, dxx_orbitU hP]
  simp only [LogJet.iw, LogJet.R, LogJet.X, jet, areaPoint, radius, orbitU]
  congr 1 <;> ring

/-- Functional version of the chart correspondence, with actual area derivatives. -/
theorem Chart.area_vacuum_iff (h : Chart u P Q Ω) (hK : K ≠ 0)
    (hG : ∀ p ∈ Ω, DifferentiableAt ℝ G p) (hH : ∀ p ∈ Ω, DifferentiableAt ℝ H p) :
    (∀ p ∈ Ω, (iwFields u P Q G H K (areaPoint p)).Vacuum) ↔
      Evolves u Ω ∧ (∀ p ∈ Ω, u.momentum p = 0) ∧ Shifts u Q G H K Ω := by
  rw [← h.vacuum_iff hK hG hH]
  exact forall_congr' fun p => forall_congr' fun hp => by
    rw [iwFields_eq ((h.smooth _ hp).differentiableAt two_ne_zero)
      (h.diffc _ hp) (h.lift.smoothP _ hp) (h.lift.smoothQ _ hp) (hG _ hp) (hH _ hp)]

/-- Constraint propagation and the complete seven IW equations in the
original areal coordinates on the image of the logarithmic chart. -/
theorem area_vacuum_of_initial_constraints
    (he : Evolves u Ω) (hr : Reconstructs u Ω P Q)
    (hK : K ≠ 0) (hs : Shifts u Q G H K Ω) (hi : Anchored u P Q Ω)
    (hc : ∀ p ∈ Ω, DifferentiableAt ℝ u.c p)
    (hG : ∀ p ∈ Ω, DifferentiableAt ℝ G p) (hH : ∀ p ∈ Ω, DifferentiableAt ℝ H p) :
    ∀ q ∈ areaPoint '' Ω, 0 < q.1 ∧ 0 < (iwFields u P Q G H K q).a ∧
      (iwFields u P Q G H K q).Vacuum := by
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨radius_pos p, iwFields_positive (he.positive p hp), ?_⟩
  rw [iwFields_eq ((he.smooth p hp).differentiableAt two_ne_zero)
    (hc p hp) (hr.smoothP p hp) (hr.smoothQ p hp) (hG p hp) (hH p hp)]
  exact vacuum_of_initial_constraints he hr hK hs hi hc hG hH p hp

end Transition.Areal

