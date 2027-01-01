module
public import Transition.ClockInverse
public import Transition.Uniform

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

/-! Matching the background on the prescribed closed interval.
The bound accounts for both the normalized field error at fixed u
and the additional translation of the reference Taub profile. -/

theorem taub_lipschitz (m u t : ℝ) :
    ‖Background.taub m u - Background.taub m t‖ ≤ m^2 * |u-t| := by
  have hb (s : ℝ) : ‖deriv (Background.taub m) s‖ ≤ m^2 := by
    rw [(Background.taub_deriv m s).deriv]
    let V := Background.taub m s
    have hc (i : Fin 4) : |V i| ≤ |m| :=
      (norm_le_pi_norm V i).trans (Background.taub_norm m s)
    have h₃ : |V 3| * |V 3| ≤ m^2 := by
      simpa [← sq] using mul_le_mul (hc 3) (hc 3) (abs_nonneg _) (abs_nonneg _)
    have h₀ : |V 0| * |V 3| ≤ m^2 := by
      simpa [← sq] using mul_le_mul (hc 0) (hc 3) (abs_nonneg _) (abs_nonneg _)
    apply (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr
    intro i
    fin_cases i <;> simp [F,Background.taub,Real.norm_eq_abs]
    · simpa [V,Background.taub,← sq] using h₃
    · exact sq_nonneg _
    · exact sq_nonneg _
    · simpa [V,Background.taub] using h₀
  exact (convex_univ).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (Background.taub_deriv m s).differentiableAt) (fun s _ => hb s)
    (mem_univ t) (mem_univ u)

def matched (L : ℝ) (A : ℝ → Base ℝ) (R : ℝ → ℝ) (t : ℝ) : Base ℝ :=
  A (inverse L R t)

def error (M L ε : ℝ) := (4 + 2*M^2) * loss L ε

structure Close (M m L ε : ℝ) (A : ℝ → Base ℝ) (R : ℝ → ℝ) : Prop extends Data L ε A R where
  bound : |m| ≤ M
  shear : ∀ u ∈ window L, ‖(A u).U - Background.taub m u‖ ≤ ε
  twist : ∀ u ∈ window L, |(A u).N| ≤ ε

variable {M m L ε t : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

namespace Close

theorem error_ge (h : Close M m L ε A R) : 4 * loss L ε ≤ error M L ε := by
  have hp := h.nonneg
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (by unfold loss; positivity)

theorem error_nonneg (h : Close M m L ε A R) : 0 ≤ error M L ε := by
  have hp := h.nonneg
  unfold error loss
  positivity

theorem near (h : Close M m L ε A R) (ht : t ∈ Icc (-L) L) :
    Uniform.Near (matched L A R t) (exp (-t)) (Uniform.taub m t) (error M L ε) := by
  have hu : inverse L R t ∈ window L := Ioo_subset_Icc_self (h.inverse_mem ht)
  have he : ε ≤ error M L ε := by linarith [h.nonneg,h.loss_ge,h.error_ge]
  refine ⟨?_,(h.tilt _ hu).trans he,(h.twist _ hu).trans he,?_⟩
  · have mh : m^2 ≤ M^2 := by nlinarith [sq_abs m,h.bound,abs_nonneg m]
    have hb := taub_lipschitz m (inverse L R t) t
    have hc := hb.trans (mul_le_mul mh (h.inverse_bound ht) (abs_nonneg _) (sq_nonneg _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (Background.taub m (inverse L R t)) _).trans
      ((add_le_add (h.shear _ hu) hc).trans (by unfold error; nlinarith [h.loss_ge,h.nonneg]))
  · rw [Uniform.clock,matched,← h.radius_inverse ht]
    exact (h.rates hu).2.trans h.error_ge

theorem inverse_hasDerivAt (h : Close M m L ε A R) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (inverse L R) (Uniform.clock (matched L A R t) (exp (-t))) t :=
  h.inverse_deriv ht

theorem speed_bound_matched (h : Close M m L ε A R) (ht : t ∈ Icc (-L) L) :
    |(matched L A R t).c / exp (-t) - 1| ≤ error M L ε :=
  (h.inverse_speed ht).2.trans h.error_ge

end Close

/-- The constant is uniform in window size and nonzero frequency.
Here P and Q are the actual and model transfers in the matched time. -/
theorem transfer (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A : ℝ → Base ℝ} {R : ℝ → ℝ} {m L ε κ : ℝ}
      {P Q : ℝ → Uniform.Op},
      Close M m L ε A R → error M L ε ≤ 1/2 → κ ≠ 0 →
      IsTransfer (Uniform.full (matched L A R) (fun s => exp (-s)) κ) P (-L) L →
      IsTransfer (Uniform.model (Uniform.taub m) (fun s => exp (-s)) κ) Q (-L) L →
      ∀ t ∈ Icc (-L) L, ‖P t - Q t‖ ≤ C*error M L ε*(t+L)*exp (C*(t+L)) := by
  obtain ⟨C,hC,h⟩ := Uniform.taub_transfer_bound M
  refine ⟨C,hC,?_⟩
  intro A R m L ε κ P Q hc hε hk hp hq t ht
  simpa only [sub_neg_eq_add] using h hc.bound hk hc.error_nonneg hε
    (fun s hs => hc.near (Ico_subset_Icc_self hs)) hp hq t ht

end Transition.Clock
