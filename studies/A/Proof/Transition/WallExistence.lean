module
public import Transition.WallSolutions
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! Existence of a globally normalized oscillator frame.

For X″ = a(t) X, use (X,X′) = r (cos θ, sin θ). The angular equation
has bounded, uniformly Lipschitz right side on each compact time slab.
Picard–Lindelöf therefore supplies angles on arbitrarily large slabs,
which agree on overlaps. The radius follows by a single quadrature.
This constructs real bases without identifying any particular Bessel
function or assuming its asymptotic normalization. -/

open Real Set
open scoped NNReal Topology

private def angleField (a : ℝ → ℝ) (t x : ℝ) := (a t + 1) * cos x ^ 2 - 1

variable {a : ℝ → ℝ} {R : ℝ}

private theorem angle_bounds (ha : Continuous a) (R : ℝ) :
    ∃ L K : ℝ≥0, ∀ t ∈ Icc (-R) R,
      LipschitzWith K (angleField a t) ∧ ∀ x, ‖angleField a t x‖ ≤ L := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    (ha.add continuous_const : Continuous (fun t => a t + 1)).continuousOn
  refine ⟨⟨|C|+1,by positivity⟩,⟨|C| * 2,by positivity⟩,?_⟩
  intro t ht
  have hc : |a t + 1| ≤ |C| := (hC t ht).trans (le_abs_self C)
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [angleField,Real.dist_eq,sub_sub_sub_cancel_right,← mul_sub,sq_sub_sq,abs_mul]
    change _ ≤ |C| * 2 * |x-y|
    have hxy : |cos x + cos y| ≤ 2 :=
      (abs_add_le ..).trans (by linarith [abs_cos_le_one x,abs_cos_le_one y])
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul hc hxy (abs_nonneg _) (abs_nonneg _))
      (abs_cos_sub_cos_le x y) (abs_nonneg _) (by positivity)
  · intro x
    rw [angleField,Real.norm_eq_abs]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_pow,abs_one]
    change _ ≤ |C| + 1
    apply add_le_add_left _ _
    simpa using mul_le_mul hc (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one x) 2)
      (sq_nonneg _) (abs_nonneg C)

private theorem angle_slab (ha : Continuous a) (x : ℝ) (R : ℝ) (hR : 0 < R) :
    ∃ θ : ℝ → ℝ, θ 0 = x ∧
      ∀ t ∈ Ioo (-R) R, HasDerivAt θ (angleField a t (θ t)) t := by
  obtain ⟨L,K,h⟩ := angle_bounds ha R
  let t₀ : Icc (-R) R := ⟨0,neg_nonpos.mpr hR.le,hR.le⟩
  have hp : IsPicardLindelof (angleField a) t₀ x ⟨L*R,by positivity⟩ 0 L K := by
    refine ⟨fun t ht => (h t ht).1.lipschitzOnWith,?_,fun t ht y _ => (h t ht).2 y,?_⟩
    · intro y _
      unfold angleField
      fun_prop
    · simp [t₀]
      exact le_rfl
  obtain ⟨θ,hθ,hd⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨θ,hθ,fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem angle_global (ha : Continuous a) (x : ℝ) :
    ∃ θ : ℝ → ℝ, θ 0 = x ∧ ∀ t, HasDerivAt θ (angleField a t (θ t)) t := by
  choose g h₀ hd using angle_slab ha x
  have hagree (R S : ℝ) (hr : 0 < R) (hs : 0 < S) (hle : R ≤ S) :
      EqOn (g R hr) (g S hs) (Ioo (-R) R) := by
    obtain ⟨_,K,hK⟩ := angle_bounds ha R
    have hu : Ioo (-R) R ⊆ Ioo (-S) S := Ioo_subset_Ioo (neg_le_neg hle) hle
    apply ODE_solution_unique_of_mem_Ioo (s := fun _ => univ) (K := K) (v := angleField a)
      (t₀ := 0)
    · exact fun t ht => (hK t (Ioo_subset_Icc_self ht)).1.lipschitzOnWith
    · exact ⟨neg_lt_zero.mpr hr,hr⟩
    · exact fun t ht => ⟨hd R hr t ht,mem_univ _⟩
    · exact fun t ht => ⟨hd S hs t (hu ht),mem_univ _⟩
    · rw [h₀ R hr,h₀ S hs]
  let r := fun t : ℝ => |t| + 1
  have hp (t : ℝ) : 0 < r t := by unfold r; positivity
  have hm (t : ℝ) : t ∈ Ioo (-(r t)) (r t) := abs_lt.mp (lt_add_one _)
  let θ := fun t : ℝ => g (r t) (hp t) t
  refine ⟨θ,h₀ _ _,fun t => ?_⟩
  apply (hd (r t) (hp t) t (hm t)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (hm t)] with u hu
  rcases le_total (r u) (r t) with h|h
  · exact hagree _ _ (hp u) (hp t) h (hm u)
  · exact (hagree _ _ (hp t) (hp u) h hu).symm

theorem oscillator_exists (ha : Continuous a) (x r₀ : ℝ) :
    ∃ j : ℝ → Shear.Jet, j 0 = ⟨r₀ * cos x,r₀ * sin x⟩ ∧ ∀ t, JetAt (a t) j t := by
  obtain ⟨θ,h₀,hd⟩ := angle_global ha x
  have hc : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  let f := fun t => (a t + 1) * cos (θ t) * sin (θ t)
  have hf : Continuous f := by unfold f; fun_prop
  let r := fun t => r₀ * Real.exp (∫ s in (0:ℝ)..t, f s)
  have dr (t : ℝ) : HasDerivAt r (r t * f t) t := by
    have di := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
    convert! di.exp.const_mul r₀ using 1
    unfold r
    ring
  refine ⟨fun t => ⟨r t * cos (θ t),r t * sin (θ t)⟩,?_,fun t => ?_⟩
  · simp [r,h₀]
  constructor
  · convert! (dr t).mul (hd t).cos using 1
    simp only [f,angleField]
    ring
  · convert! (dr t).mul (hd t).sin using 1
    simp only [f,angleField]
    linear_combination -(r t * (a t + 1) * cos (θ t)) * sin_sq_add_cos_sq (θ t)

theorem oscillator_pair (ha : Continuous a) :
    ∃ b : ℝ → Shear.Pair, (b 0).valid ∧
      (∀ t, JetAt (a t) (fun s => (b s).J) t) ∧
      (∀ t, JetAt (a t) (fun s => (b s).Y) t) := by
  obtain ⟨j,hj,dj⟩ := oscillator_exists ha 0 1
  obtain ⟨k,hk,dk⟩ := oscillator_exists ha (π/2) Shear.wr
  refine ⟨fun t => ⟨j t,k t⟩,?_,dj,dk⟩
  simp [Shear.Pair.valid,Shear.bracket,hj,hk]

/-- Every continuous frequency admits a real normalized oscillator basis. -/
theorem frame_exists (m : ℝ) {z : ℝ → ℝ} (hz : Continuous z) :
    ∃ b : ℝ → Shear.Frame, (b 0).valid ∧ ∀ t, FrameAt m z b t := by
  obtain ⟨u,hu,uj,uy⟩ := oscillator_pair (hz.pow 2).neg
  obtain ⟨v,hv,vj,vy⟩ := oscillator_pair (continuous_const.sub (hz.pow 2) :
    Continuous (fun t => m^2 - z t ^ 2))
  exact ⟨fun t => ⟨u t,v t⟩,⟨hu,hv⟩,fun t => ⟨uj t,uy t,vj t,vy t⟩⟩

end Transition.Wall
