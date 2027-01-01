module
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
namespace Bianchi32.Variation
open Set Filter Metric Asymptotics
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! A short-time estimate for the spatial derivative of a complete flow.
The maximum is taken over both signs of time. -/

variable {F : E → E} {D : Set E} {r K B : ℝ} {k : ℝ≥0}

lemma short_bound {g g' : ℝ → E} (hr : 0 < r) (hk : 0 ≤ K) (hb : 0 ≤ B)
    (hs : K*r ≤ 1/2) (hd : ∀ t ∈ Icc (-r) r, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc (-r) r, ‖g' t‖ ≤ K*‖g t‖ + B) (t : ℝ) (ht : t ∈ Icc (-r) r) :
    ‖g t‖ ≤ 2*(‖g 0‖ + r*B) := by
  have h0 : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  obtain ⟨s,hmem,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩
    (HasDerivAt.continuousOn hd).norm
  have hb' (u : ℝ) (hu : u ∈ Icc (-r) r) : ‖g' u‖ ≤ K*‖g s‖ + B :=
    (h u hu).trans (add_le_add_left (mul_le_mul_of_nonneg_left (hm hu) hk) _)
  have he := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt) hb' h0 hmem
  rw [sub_zero, Real.norm_eq_abs] at he
  have he' := he.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hmem) (by positivity))
  apply (hm ht : ‖g t‖ ≤ ‖g s‖).trans
  linarith only [norm_le_norm_sub_add (g s) (g 0), he',
    mul_le_mul_of_nonneg_right hs (norm_nonneg (g s))]

lemma taylor_bound (hF : Differentiable ℝ F) (hD : Convex ℝ D)
    (hl : LipschitzOnWith k (fderiv ℝ F) D) {x z : E} (hx : x ∈ D) (hz : z ∈ D) :
    ‖F z - F x - fderiv ℝ F x (z-x)‖ ≤ k*‖z-x‖*‖z-x‖ := by
  have hc := hD.inter (convex_closedBall x ‖z-x‖)
  refine hc.norm_image_sub_le_of_norm_fderiv_le' (fun y _ => hF y) ?_
    ⟨hx,mem_closedBall_self (norm_nonneg _)⟩ ⟨hz,by rw [mem_closedBall,dist_eq_norm]⟩
  intro y hy
  exact (hl.norm_sub_le hy.1 hx).trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hy.2) k.coe_nonneg)

lemma short_distance (hF : Differentiable ℝ F) (hD : Convex ℝ D) (hr : 0 < r)
    (hk : 0 ≤ K) (hs : K*r ≤ 1/2) (hb : ∀ x ∈ D, ‖fderiv ℝ F x‖ ≤ K)
    {A B : ℝ → E}
    (hA : ∀ t ∈ Icc (-r) r, HasDerivAt A (F (A t)) t ∧ A t ∈ D)
    (hB : ∀ t ∈ Icc (-r) r, HasDerivAt B (F (B t)) t ∧ B t ∈ D)
    (t : ℝ) (ht : t ∈ Icc (-r) r) : ‖A t - B t‖ ≤ 2*‖A 0 - B 0‖ := by
  have h (u : ℝ) (hu : u ∈ Icc (-r) r) :
      ‖F (A u) - F (B u)‖ ≤ K*‖A u - B u‖ + 0 := by
    rw [add_zero]
    exact hD.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hF x) hb
      (hB u hu).2 (hA u hu).2
  simpa only [mul_zero,add_zero,Pi.sub_apply] using short_bound hr hk le_rfl hs
    (fun u hu => (hA u hu).1.sub (hB u hu).1) h t ht

lemma short_remainder (hF : Differentiable ℝ F) (hD : Convex ℝ D) (hr : 0 < r)
    (hk : 0 ≤ K) (hs : K*r ≤ 1/2) (hb : ∀ x ∈ D, ‖fderiv ℝ F x‖ ≤ K)
    (hl : LipschitzOnWith k (fderiv ℝ F) D)
    {A B : ℝ → E}
    (hA : ∀ t ∈ Icc (-r) r, HasDerivAt A (F (A t)) t ∧ A t ∈ D)
    (hB : ∀ t ∈ Icc (-r) r, HasDerivAt B (F (B t)) t ∧ B t ∈ D)
    {P : ℝ → E →L[ℝ] E} (hp : P 0 = ContinuousLinearMap.id ℝ E)
    (hd : ∀ t ∈ Icc (-r) r, HasDerivAt P ((fderiv ℝ F (B t)).comp (P t)) t)
    (t : ℝ) (ht : t ∈ Icc (-r) r) :
    ‖A t - B t - P t (A 0 - B 0)‖ ≤ (8*r*k*‖A 0 - B 0‖)*‖A 0 - B 0‖ := by
  let v := A 0 - B 0
  let R := fun u => A u - B u - P u v
  let R' := fun u => F (A u) - F (B u) - fderiv ℝ F (B u) (P u v)
  have hR (u : ℝ) (hu : u ∈ Icc (-r) r) : HasDerivAt R (R' u) u := by
    have hu' : HasDerivAt (fun s => P s v) (fderiv ℝ F (B u) (P u v)) u := by
      simpa only [map_zero,add_zero,ContinuousLinearMap.comp_apply] using
        (hd u hu).clm_apply (hasDerivAt_const u v)
    exact ((hA u hu).1.sub (hB u hu).1).sub hu'
  have hR' (u : ℝ) (hu : u ∈ Icc (-r) r) :
      ‖R' u‖ ≤ K*‖R u‖ + k*(2*‖v‖)*(2*‖v‖) := by
    have he : R' u = fderiv ℝ F (B u) (R u) +
        (F (A u) - F (B u) - fderiv ℝ F (B u) (A u - B u)) := by
      simp only [R,R',map_sub]
      abel
    rw [he]
    apply (norm_add_le _ _).trans
    refine add_le_add ((fderiv ℝ F (B u)).le_of_opNorm_le (hb _ (hB u hu).2) _) ?_
    apply (taylor_bound hF hD hl (hB u hu).2 (hA u hu).2).trans
    have hdist : ‖A u - B u‖ ≤ 2*‖v‖ := short_distance hF hD hr hk hs hb hA hB u hu
    gcongr
  have h0 : R 0 = 0 := by simp [R,v,hp]
  have hw := short_bound hr hk (by positivity) hs hR hR' t ht
  rw [h0,norm_zero,zero_add] at hw
  exact hw.trans_eq (by unfold v; ring)

lemma variation_hasFDerivAt (hF : Differentiable ℝ F) (hD : Convex ℝ D) (hr : 0 < r)
    (hk : 0 ≤ K) (hs : K*r ≤ 1/2) (hb : ∀ x ∈ D, ‖fderiv ℝ F x‖ ≤ K)
    (hl : LipschitzOnWith k (fderiv ℝ F) D)
    {φ : ℝ → E → E} {x : E} (h0 : ∀ z, φ 0 z = z)
    (hφ : ∀ᶠ z in 𝓝 x, ∀ t ∈ Icc (-r) r,
      HasDerivAt (fun s => φ s z) (F (φ t z)) t ∧ φ t z ∈ D)
    {P : ℝ → E →L[ℝ] E} (hp : P 0 = ContinuousLinearMap.id ℝ E)
    (hd : ∀ t ∈ Icc (-r) r, HasDerivAt P ((fderiv ℝ F (φ t x)).comp (P t)) t)
    (t : ℝ) (ht : t ∈ Icc (-r) r) :
    HasFDerivAt (φ t) (P t) x := by
  rw [hasFDerivAt_iff_isLittleO,isLittleO_iff]
  intro c hc
  have he : Continuous (fun z => 8*r*k*‖z-x‖) := by fun_prop
  have he' : 8*r*k*‖x-x‖ < c := by simpa using hc
  filter_upwards [hφ,he.continuousAt.eventually (gt_mem_nhds he')] with z hz hz'
  have hu := short_remainder hF hD hr hk hs hb hl hz hφ.self_of_nhds hp hd t ht
  simp only [h0] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right hz'.le (norm_nonneg _))

end Bianchi32.Variation
