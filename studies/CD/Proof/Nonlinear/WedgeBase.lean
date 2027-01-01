module
public import Transition.CurvedBase
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open Transition Transition.Curved Filter
open scoped Topology

/-! Quadratic Weyl invariants on the space of all areal curvature jets.
The first invariant can be negative. The logarithm is taken after
absolute value and only differentiated away from zero. -/

/-- Scaled Kretschmann and oriented dual contractions. -/
def scalars (q : Jet) : ℝ × ℝ := ((traces q).1, (traces q).2.1)

private theorem inner_smooth {A B : Jet → Sym} (ha : ContDiff ℝ 1 A)
    (hb : ContDiff ℝ 1 B) : ContDiff ℝ 1 (fun q => inner (A q) (B q)) := by
  unfold Curved.inner Weyl.dot
  fun_prop

theorem scalars_smooth : ContDiff ℝ 1 scalars := by
  have he : ContDiff ℝ 1 electric := by
    unfold electric j Weyl.j lapseE
    fun_prop
  have hm : ContDiff ℝ 1 magnetic := by
    unfold magnetic j Weyl.j lapseE
    fun_prop
  exact (contDiff_const.mul ((inner_smooth he he).sub (inner_smooth hm hm))).prodMk
    (contDiff_const.mul (inner_smooth he hm))

def variation (q v : Jet) := fderiv ℝ scalars q v

/-- The area-gradient clock χ is minus twice the logarithm of the lapse. -/
def readings (q : Jet) (χ : ℝ) : ℝ × ℝ :=
  (Real.log |(scalars q).1| + 2*χ, (scalars q).2 / (scalars q).1)

def response (q v : Jet) (dχ : ℝ) : ℝ × ℝ :=
  let F := (scalars q).1
  let G := (scalars q).2
  let f := (variation q v).1
  let g := (variation q v).2
  (f/F + 2*dχ, (g*F-G*f)/F^2)

theorem readings_deriv {q : ℝ → Jet} {χ : ℝ → ℝ} {v : Jet} {dχ s : ℝ}
    (hq : HasDerivAt q v s) (hχ : HasDerivAt χ dχ s) (hf : (scalars (q s)).1 ≠ 0) :
    HasDerivAt (fun t => readings (q t) (χ t)) (response (q s) v dχ) s := by
  have h : HasDerivAt (fun t => scalars (q t)) (variation (q s) v) s :=
    (scalars_smooth.differentiable one_ne_zero (q s)).hasFDerivAt.comp_hasDerivAt s hq
  have h₁ : HasDerivAt (fun t => (scalars (q t)).1) (variation (q s) v).1 s := h.fst
  have h₂ : HasDerivAt (fun t => (scalars (q t)).2) (variation (q s) v).2 s := h.snd
  simp only [readings, Real.log_abs]
  exact ((h₁.log hf).fun_add (hχ.const_mul 2)).prodMk (h₂.fun_div h₁ hf)

def det (a b : ℝ × ℝ) : ℝ := a.1*b.2-a.2*b.1

/-- The ξ derivative in group coordinates is −4p times the p derivative.
This coefficient extends the wedge divided by p across p = 0. -/
def coefficient (q τ p : Jet) (χτ χp : ℝ) : ℝ :=
  -4 * det (response q τ χτ) (response q p χp)

theorem spatial_factor (q τ p : Jet) (χτ χp r : ℝ) :
    det (response q τ χτ) (response q ((-4*r) • p) (-4*r*χp)) =
      r * coefficient q τ p χτ χp := by
  simp only [coefficient, det, response, variation, map_smul, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

variable {ι : Type*} {l : Filter ι} {q τ p : ι → Jet} {χτ χp : ι → ℝ}
  {q₀ τ₀ p₀ : Jet} {a b : ℝ}

theorem response_limit (hq : Tendsto q l (𝓝 q₀)) (ht : Tendsto τ l (𝓝 τ₀))
    (ha : Tendsto χτ l (𝓝 a)) (hf : (scalars q₀).1 ≠ 0) :
    Tendsto (fun i => response (q i) (τ i) (χτ i)) l (𝓝 (response q₀ τ₀ a)) := by
  have hu := (scalars_smooth.continuous.tendsto q₀).comp hq
  have hc : Continuous (fun z : Jet × Jet => variation z.1 z.2) :=
    ((scalars_smooth.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_snd
  have hd := (hc.tendsto (q₀,τ₀)).comp (hq.prodMk_nhds ht)
  exact ((hd.fst_nhds.div hu.fst_nhds hf).add (tendsto_const_nhds.mul ha)).prodMk_nhds
    (((hd.snd_nhds.mul hu.fst_nhds).sub (hu.snd_nhds.mul hd.fst_nhds)).div (hu.fst_nhds.pow 2) (pow_ne_zero 2 hf))

/-- The limit uses unrestricted jets, so off-diagonal and twist entries may
be nonzero all along the approximating orbit. -/
theorem coefficient_limit (hq : Tendsto q l (𝓝 q₀)) (ht : Tendsto τ l (𝓝 τ₀))
    (hp : Tendsto p l (𝓝 p₀)) (ha : Tendsto χτ l (𝓝 a)) (hb : Tendsto χp l (𝓝 b))
    (hf : (scalars q₀).1 ≠ 0) :
    Tendsto (fun i => coefficient (q i) (τ i) (p i) (χτ i) (χp i)) l
      (𝓝 (coefficient q₀ τ₀ p₀ a b)) := by
  have h₁ := response_limit hq ht ha hf
  have h₂ := response_limit hq hp hb hf
  exact tendsto_const_nhds.mul ((h₁.fst_nhds.mul h₂.snd_nhds).sub (h₁.snd_nhds.mul h₂.fst_nhds))

end Nonlinear.Wedge
