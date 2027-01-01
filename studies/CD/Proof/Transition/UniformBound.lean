module
public import Transition.UniformSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.Uniform
open Tilt

/-! # Uniform lower order comparison at every nonzero frequency

Only U, ε, N and the inverse clock rate are compared. We use exactly the
same value of σ in both parameter tuples. Its contribution to the reference
operator vanishes since the reference twist strength is zero. -/

def parameters (a : Base ℝ) (R κ : ℝ) : Param :=
  (a.toComplex.U, a.e, a.N, clock a R, sigma a κ)

def baseline (U : Vec ℝ) (σ : ℂ) : Param :=
  ((fun i => (U i : ℂ)),0,0,1,σ)

theorem family_actual (a : Base ℝ) (R κ : ℝ) :
    family (parameters a R κ) = actual a R κ := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := pack.surjective y
  rw [family, actual, block_pack, block_pack]
  simp only [Base.augLower, Base.B, Base.M, parameters, formal, Base.e, Base.toComplex,
    mul_one, Complex.ofReal_mul]

theorem family_reference (U : Vec ℝ) (σ : ℂ) :
    family (baseline U σ) = reference U := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := pack.surjective y
  rw [family, reference, block_pack, block_pack]
  simp [Base.augLower, baseline, formal, Base.e, Base.toComplex]

structure Near (a : Base ℝ) (R : ℝ) (U : Vec ℝ) (δ : ℝ) : Prop where
  shear : ‖a.U-U‖ ≤ δ
  tilt : |a.e| ≤ δ
  twist : |a.N| ≤ δ
  time : |clock a R - 1| ≤ δ

variable {a : Base ℝ} {U : Vec ℝ} {R δ M κ : ℝ}

theorem Near.nonneg (h : Near a R U δ) : 0 ≤ δ :=
  (abs_nonneg _).trans h.tilt

theorem Near.sigma_le (h : Near a R U δ) (hd : δ ≤ 1/2) (hk : κ ≠ 0) :
    ‖sigma a κ‖ ≤ 2 := by
  have H := (le_abs_self a.N).trans (h.twist.trans hd)
  have hl : 1/2 ≤ |a.lam| := by
    refine le_trans ?_ (neg_le_abs _)
    unfold Base.lam
    linarith
  simpa [sigma] using a.infrared_bound κ (1/2) hk (by norm_num) hl

theorem Near.dist (h : Near a R U δ) (κ : ℝ) :
    ‖parameters a R κ - baseline U (sigma a κ)‖ ≤ δ := by
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub,
    parameters, baseline, sub_zero, sub_self, norm_zero]
  refine ⟨?_,?_,?_,?_,h.nonneg⟩
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    change ‖(a.U i : ℂ) - (U i : ℂ)‖ ≤ δ
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (norm_le_pi_norm (a.U-U) i).trans h.shear
  · simpa using h.tilt
  · simpa using h.twist
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,Real.norm_eq_abs]
    exact h.time

theorem Near.mem (h : Near a R U δ) (hd : δ ≤ 1/2) (hU : ‖U‖ ≤ M) (hk : κ ≠ 0) :
    parameters a R κ ∈ box M ∧ baseline U (sigma a κ) ∈ box M := by
  have hσ := h.sigma_le hd hk
  have hu : ‖a.U‖ ≤ M+1 := by
    linarith [norm_le_norm_sub_add a.U U, h.shear]
  have hi : ‖(fun i => (U i : ℂ))‖ ≤ M+1 := by
    rw [pi_norm_le_iff_of_nonempty]
    intro i
    rw [Complex.norm_real]
    exact ((norm_le_pi_norm U i).trans hU).trans (by linarith)
  rw [mem_box,mem_box]
  constructor
  · refine ⟨?_,?_,?_,?_,hσ⟩
    · rw [pi_norm_le_iff_of_nonempty]
      intro i
      change ‖(a.U i : ℂ)‖ ≤ M+1
      rw [Complex.norm_real]
      exact (norm_le_pi_norm a.U i).trans hu
    · simpa [parameters] using h.tilt.trans hd
    · simpa [parameters] using h.twist.trans (show δ ≤ 1 by linarith)
    · simp [parameters]
      have ht := abs_le.mp h.time
      rw [abs_le]
      constructor <;> linarith
  · refine ⟨hi,?_,?_,?_,hσ⟩ <;> norm_num [baseline]

theorem family_bounds (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ (∀ p ∈ box M, ‖family p‖ ≤ C) ∧
      ∀ p ∈ box M, ∀ q ∈ box M, ‖family p-family q‖ ≤ C*‖p-q‖ := by
  have hf : ContDiffOn ℝ 1 family (box M) := (smooth_family M).restrict_scalars ℝ
  obtain ⟨L,hL⟩ := hf.exists_lipschitzOnWith one_ne_zero (box_convex M) (box_compact M)
  obtain ⟨K,hK⟩ := (box_compact M).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max 1 (max K L), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun p hp => (hK p hp).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro p hp q hq
  exact (hL.norm_sub_le hp hq).trans
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))

/-- The constant is chosen before the frequency, clock, duration, and
two shears. No smallness condition involves |κ|. -/
theorem lower_bound (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Base ℝ} {U : Vec ℝ} {R κ δ : ℝ},
      ‖U‖ ≤ M → Near a R U δ → δ ≤ 1/2 → κ ≠ 0 →
      ‖actual a R κ‖ ≤ C ∧ ‖reference U‖ ≤ C ∧
        ‖actual a R κ - reference U‖ ≤ C*δ := by
  obtain ⟨C,hC,hK,hL⟩ := family_bounds M
  refine ⟨C,hC,?_⟩
  intro a U R κ δ hU h hd hk
  obtain ⟨hp,hq⟩ := h.mem hd hU hk
  rw [← family_actual, ← family_reference U (sigma a κ)]
  exact ⟨hK _ hp, hK _ hq, (hL _ hp _ hq).trans (mul_le_mul_of_nonneg_left (h.dist κ) hC.le)⟩

end Transition.Uniform
