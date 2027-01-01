module
public import Bianchi51.Common
public import Bianchi51.Ties

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport
open BianchiAttractor (Vec)
open Set MeasureTheory

/-! Slicing the four-dimensional set of normalized centers. The backward
angle, the affine coefficient and the height remain fixed along the slice.
The forward angle is then lifted to the projective chart. -/

private theorem center_fiber {S : Set Center} (hs : MeasurableSet S) (hp : volume S ≠ 0) :
    ∃ (q a h : ℝ) (P : Set ℝ), volume P ≠ 0 ∧ ∀ p ∈ P, ![p,q,a,h] ∈ S := by
  let e : Center ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have he : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).symm _
  have hm := he.measurable hs
  have hn : volume (e.symm ⁻¹' S) ≠ 0 := by
    rwa [he.measure_preimage hs.nullMeasurableSet]
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm hm] at hn
  have hf : ∃ y : Fin 3 → ℝ, volume ((fun p : ℝ => (p,y)) ⁻¹' (e.symm ⁻¹' S)) ≠ 0 := by
    by_contra! h
    apply hn
    simp_rw [h]
    simp
  obtain ⟨y,hy⟩ := hf
  refine ⟨y 0,y 1,y 2,_,hy,?_⟩
  intro p h
  have hpy : e ![p,y 0,y 1,y 2] = (p,y) := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  change e.symm (p,y) ∈ S at h
  rwa [←hpy,e.symm_apply_apply] at h

attribute [local fun_prop] Real.differentiable_arctan in
private theorem angular_fiber {P : Set ℝ} (hp : volume P ≠ 0) :
    ∃ n : ℤ, volume (angle n ⁻¹' P) ≠ 0 := by
  by_contra! h
  apply hp
  have hn (n : ℤ) : volume (angle n '' (angle n ⁻¹' P)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_ (h n)
    exact (show Differentiable ℝ (angle n) by unfold angle; fun_prop).differentiableOn
  refine measure_mono_null ?_ (measure_union_null ((countable_range pole).measure_zero _)
    (measure_iUnion_null hn))
  intro p hP
  obtain ⟨n,hl,hr⟩ := strip p
  rcases hl.eq_or_lt with he|hl
  · exact Or.inl ⟨n,he⟩
  obtain ⟨x,rfl⟩ := angle_surj hl hr
  exact Or.inr (mem_iUnion.mpr ⟨n,x,hP,rfl⟩)

private theorem wave_chart (n : ℤ) (x : ℝ) :
    wave (angle n x) = unitDir (base.pt x) := by
  rw [wave_angle,←spin_one]
  simp [base,pt,num,den]

/-- A positive-measure family of realized rays with fixed backward direction,
fixed positive affine coefficients and generic forward parameters. -/
theorem slice_centers
    {D : Set Vec} {S : Set Center} (hs : MeasurableSet S) (hp : volume S ≠ 0)
    (ha : ∀ c ∈ S, Good Chamber.exceptional c ∧
      Realized D (line (c 0) (c 1) (c 2) (c 3)) (wave (c 0))) :
    ∃ (q a b : ℝ) (U : Set ℝ), Nonquad q ∧ 0 < a ∧ 0 < b ∧ volume U ≠ 0 ∧
      ∀ x ∈ U, Generic q x ∧
        Realized D (joint (mulW a (unitDir (base.pt q))) (unitDir (base.pt x)) b)
          (unitDir (base.pt x)) := by
  obtain ⟨θ,a,h,P,hP,hf⟩ := center_fiber hs hp
  obtain ⟨p,hp'⟩ := nonempty_of_measure_ne_zero hP
  have hg := (ha _ (hf p hp')).1
  obtain ⟨m,q,hq,he⟩ := backward (show θ ∉ exceptional from hg.1)
  obtain ⟨n,hn⟩ := angular_fiber hP
  refine ⟨q,a,h-a,(angle n ⁻¹' P) \ {x : ℝ | ¬ Generic q x},hq,
    hg.2.1,sub_pos.mpr hg.2.2.1,?_,?_⟩
  · rwa [measure_sdiff_null ((generic_countable hq).measure_zero _)]
  rintro x ⟨hx,hx'⟩
  refine ⟨not_not.mp hx',?_⟩
  have hr : Realized D (line (angle n x) θ a h) (wave (angle n x)) :=
    (ha _ (hf _ hx)).2
  rwa [line,←he,wave_chart,wave_chart] at hr

end Bianchi51
