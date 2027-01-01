module
public import BianchiPast.Path
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! First-order determinant expansion, with a continuous divided difference
at zero. This permits uniform small Euler steps over a compact set. -/

abbrev Vec := Fin 4 → ℝ
abbrev End4 := Vec →L[ℝ] Vec
abbrev Perm4 := Equiv.Perm (Fin 4)

def diagonal (A : End4) := ∑ i : Fin 4, A (Pi.single i 1) i
def linStep (A : End4) (t : ℝ) : End4 := ContinuousLinearMap.id ℝ Vec + t • A
def delta (σ : Perm4) (i : Fin 4) : ℝ := if σ i = i then 1 else 0
def entry (A : End4) (σ : Perm4) (i : Fin 4) := A (Pi.single i 1) (σ i)
def part (A : End4) (t : ℝ) (σ : Perm4) :=
  let d := delta σ
  let a := entry A σ
  let b := fun i => d i + t*a i
  a 0*b 1*b 2*b 3 + d 0*a 1*b 2*b 3 + d 0*d 1*a 2*b 3 + d 0*d 1*d 2*a 3
def quotient (A : End4) (t : ℝ) :=
  ∑ σ : Perm4, ((Equiv.Perm.sign σ : ℤ) : ℝ) * part A t σ

lemma expand_det (A : End4) (t : ℝ) :
    (linStep A t).det = 1 + t * quotient A t := by
  have one : (1:ℝ) = ∑ σ : Perm4, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, delta σ i := by
    simpa [delta,Matrix.one_apply] using
      ((Matrix.det_one (n := Fin 4) (R := ℝ)).symm.trans
      (Matrix.det_apply' (1 : Matrix (Fin 4) (Fin 4) ℝ)))
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_apply',
    one,quotient,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have hx (i : Fin 4) :
      LinearMap.toMatrix' (linStep A t).toLinearMap (σ i) i =
        delta σ i + t*entry A σ i := by
    simp [LinearMap.toMatrix'_apply,linStep,delta,entry,Pi.single_apply]
  simp only [hx,Fin.prod_univ_four,part]
  ring

lemma fixes_else (σ : Perm4) (hn : σ ≠ 1) (i : Fin 4) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hn
  apply Equiv.ext
  intro j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra ne
    exact ne (σ.injective (h _ ne))
  · exact h j hj

lemma quotient_zero (A : End4) : quotient A 0 = diagonal A := by
  unfold quotient
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)]
  · simp [part,delta,entry,diagonal,Fin.sum_univ_four]
  intro σ _ hn
  have he (i : Fin 4) (A0 A1 A2 A3 : ℝ)
      (h0 : i ≠ 0 → A0 = delta σ 0) (h1 : i ≠ 1 → A1 = delta σ 1)
      (h2 : i ≠ 2 → A2 = delta σ 2) (h3 : i ≠ 3 → A3 = delta σ 3) :
      A0*A1*A2*A3 = 0 := by
    obtain ⟨j,hj,hj'⟩ := fixes_else σ hn i
    have hz : delta σ j = 0 := ite_eq_right hj'
    fin_cases j
    · change delta σ 0 = 0 at hz
      rw [h0 (Ne.symm hj),hz]; ring
    · change delta σ 1 = 0 at hz
      rw [h1 (Ne.symm hj),hz]; ring
    · change delta σ 2 = 0 at hz
      rw [h2 (Ne.symm hj),hz]; ring
    · change delta σ 3 = 0 at hz
      rw [h3 (Ne.symm hj),hz]; ring
  simp only [part,zero_mul,add_zero]
  rw [he 0 (entry A σ 0) _ _ _ (by simp) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
      he 1 _ (entry A σ 1) _ _ (fun _ => rfl) (by simp) (fun _ => rfl) (fun _ => rfl),
      he 2 _ _ (entry A σ 2) _ (fun _ => rfl) (fun _ => rfl) (by simp) (fun _ => rfl),
      he 3 _ _ _ (entry A σ 3) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by simp)]
  ring

lemma continuous_quotient : Continuous (fun z : End4 × ℝ => quotient z.1 z.2) := by
  unfold quotient part entry
  fun_prop

variable {F : Vec → Vec} {S : Set Vec} {c : ℝ}

def divergence (F : Vec → Vec) (x : Vec) := diagonal (fderiv ℝ F x)

attribute [local irreducible] quotient
set_option maxHeartbeats 300000 in
lemma uniform_det (hc : IsCompact S) (hf : ContDiff ℝ 1 F)
    (hdiv : ∀ x ∈ S, c < divergence F x) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ y : Vec, dist y x < r → ∀ t : ℝ, 0 < t → t < r →
      1+c*t ≤ (linStep (fderiv ℝ F y) t).det := by
  let p := fun z : (ℝ × Vec) × Vec =>
    quotient (fderiv ℝ F (z.2+z.1.2)) z.1.1
  have cp : Continuous p := by
    have hf' := hf.continuous_fderiv one_ne_zero
    have h1 : Continuous (fun z : (ℝ × Vec) × Vec => fderiv ℝ F (z.2+z.1.2)) :=
      hf'.comp (show Continuous (fun z : (ℝ × Vec) × Vec => z.2+z.1.2) by fun_prop)
    have h2 : Continuous (fun z : (ℝ × Vec) × Vec => z.1.1) := by fun_prop
    have hh := continuous_quotient.comp (h1.prodMk h2)
    simp only [Function.comp_def] at hh
    exact hh
  have he : ∀ᶠ z : ℝ × Vec in 𝓝 (0,0), ∀ x ∈ S, c < p (z,x) := by
    apply hc.eventually_forall_of_forall_eventually (P := fun z x => c < p (z,x))
    intro x hx
    have hh : c < p ((0,0),x) := by simpa [p,quotient_zero,divergence] using hdiv x hx
    exact (cp.continuousAt (x := ((0,0),x))).eventually (lt_mem_nhds hh)
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨r,hr,fun x hx y hy t ht htr => ?_⟩
  have hu : dist (t,y-x) ((0,0) : ℝ × Vec) < r := by
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero,abs_of_pos ht,dist_zero_right,← dist_eq_norm]
    exact ⟨htr,hy⟩
  have hp := hs hu x hx
  change c < quotient (fderiv ℝ F (x+(y-x))) t at hp
  rw [add_sub_cancel] at hp
  rw [expand_det,mul_comm c]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hp.le ht.le) _

end BianchiAttractor

