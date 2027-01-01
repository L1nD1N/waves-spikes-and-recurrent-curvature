module
public import BianchiAttractor.Determinant

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! A compact forward invariant set in a region of strictly positive
divergence has zero volume. Instead of assuming smooth dependence of
an ODE flow on its initial data, we use the exact Jacobian of each
Euler step. The approximation is uniform over any fixed finite time. -/

open MeasureTheory
open scoped ENNReal NNReal

def step (F : Vec → Vec) (d : ℝ) (x : Vec) := x + d • F x
def forward (F : Vec → Vec) (S : Set Vec) : Prop :=
  ∀ x ∈ S, ∃ f : ℝ → Vec, f 0 = x ∧ (∀ t, HasDerivAt f (F (f t)) t) ∧ ∀ t ≥ 0, f t ∈ S

variable {F : Vec → Vec} {S U : Set Vec} {d c B : ℝ} {k : ℝ≥0}

lemma cont_step (hf : ContDiff ℝ 1 F) (d : ℝ) : Continuous (step F d) :=
  continuous_id.add (hf.continuous.const_smul d)

lemma step_lip (hd : 0 < d) (hk : LipschitzOnWith k F U) {x y : Vec}
    (hx : x ∈ U) (hy : y ∈ U) :
    dist (step F d x) (step F d y) ≤ (1+d*k)*dist x y := by
  have hh := dist_add_add_le x (d • F x) y (d • F y)
  unfold step
  apply hh.trans
  rw [dist_eq_norm (d • _),← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd,← dist_eq_norm]
  nlinarith only [mul_le_mul_of_nonneg_left (hk.dist_le_mul x hx y hy) hd.le]

lemma step_inj (hd : 0 < d) (hk : LipschitzOnWith k F U) (hdk : d*k < 1) :
    InjOn (step F d) U := by
  intro x hx y hy he
  have he' : x-y = d • (F y-F x) := by
    rw [smul_sub,sub_eq_sub_iff_add_eq_add]
    exact (show x+d • F x = y+d • F y from he).trans (add_comm _ _)
  have he'' : dist x y = d * dist (F x) (F y) := by
    rw [dist_eq_norm,he',norm_smul,Real.norm_eq_abs,abs_of_pos hd,← dist_eq_norm,dist_comm (F y)]
  by_contra hn
  nlinarith only [he'',mul_le_mul_of_nonneg_left (hk.dist_le_mul x hx y hy) hd.le,
    mul_lt_mul_of_pos_right hdk (dist_pos.mpr hn)]

theorem volume_step (hF : ContDiff ℝ 1 F) (hc : 0 < c) (hd : 0 < d) (hs : IsCompact S)
    (hi : InjOn (step F d) S)
    (hj : ∀ x ∈ S, 1+c*d ≤ (linStep (fderiv ℝ F x) d).det) :
    (1+c*d)*volume.real S ≤ volume.real (step F d '' S) := by
  let G := fun x => linStep (fderiv ℝ F x) d
  have hh (x : Vec) (_ : x ∈ S) : HasFDerivWithinAt (step F d) (G x) S x := by
    have hu := (hF.differentiable one_ne_zero x).hasFDerivAt
    exact ((hasFDerivAt_id x).add (hu.const_smul d)).hasFDerivWithinAt
  have h1 := lintegral_abs_det_fderiv_le_addHaar_image volume hs.measurableSet hh hi
  have h2 : (∫⁻ _ in S, ENNReal.ofReal (1+c*d) ∂volume) ≤
      ∫⁻ x in S, ENNReal.ofReal |(G x).det| ∂volume :=
    setLIntegral_mono' hs.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal ((hj x hx).trans (le_abs_self _))
  rw [setLIntegral_const] at h2
  have h3 := ENNReal.toReal_mono (hs.image (cont_step hF d)).measure_lt_top.ne (h2.trans h1)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1+c*d)] at h3

lemma truncation (hd : 0 < d) (hk : LipschitzOnWith k F U) (hs : S ⊆ U)
    (hb : ∀ x ∈ S, ‖F x‖ ≤ B) {g : ℝ → Vec}
    (hg : ∀ t, HasDerivAt g (F (g t)) t) (hm : ∀ t ≥ 0, g t ∈ S) :
    dist (step F d (g 0)) (g d) ≤ k*B*d^2 := by
  have h1 (t : ℝ) (ht : t ∈ Icc 0 d) : dist (g t) (g 0) ≤ B*t := by
    simpa [dist_eq_norm] using norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := d) (fun u _ => (hg u).hasDerivWithinAt)
      (fun u hu => hb _ (hm u hu.1)) t ht
  have ht (t : ℝ) : HasDerivAt (fun u => g u - u • F (g 0)) (F (g t)-F (g 0)) t := by
    simpa using! (hg t).sub ((hasDerivAt_id' t).smul_const (F (g 0)))
  have hb' (t : ℝ) (h : t ∈ Ico 0 d) : ‖F (g t)-F (g 0)‖ ≤ k*(B*d) := by
    have hB := (norm_nonneg _).trans (hb _ (hm 0 le_rfl))
    rw [← dist_eq_norm]
    exact (hk.dist_le_mul _ (hs (hm t h.1)) _ (hs (hm 0 le_rfl))).trans
      (mul_le_mul_of_nonneg_left ((h1 t ⟨h.1,h.2.le⟩).trans
        (mul_le_mul_of_nonneg_left h.2.le hB)) k.coe_nonneg)
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := d)
    (fun u _ => (ht u).hasDerivWithinAt) hb' d (right_mem_Icc.mpr hd.le)
  rw [dist_comm,dist_eq_norm,step,add_comm (g 0),← sub_sub]
  simpa only [zero_smul,sub_zero,mul_assoc,pow_two] using he

end BianchiAttractor

