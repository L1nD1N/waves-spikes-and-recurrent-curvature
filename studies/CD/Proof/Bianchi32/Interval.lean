module
public import Bianchi32.Transport
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Bianchi32.Transport
open Set

/-! Continuation on a closed initial parameter segment. The two endpoints
may stop on entirely different section boundaries. We never assume a
uniform number of wall impacts. -/

variable {a b c L : ℝ} {f g : ℝ → ℝ}

theorem comparison (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ t ∈ Ioo a b,
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ g t ∧ deriv f t ≠ 0 ∧
        |deriv g t| ≤ L * |deriv f t|) :
    |g b - g a| ≤ L * |f b - f a| := by
  obtain ⟨x,hx,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (deriv f) hab hf
    (fun t ht => (hd t ht).1.hasDerivAt) g (deriv g) hg
    (fun t ht => (hd t ht).2.1.hasDerivAt)
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (hd x hx).2.2.1)
  rw [←abs_mul,he,abs_mul]
  calc
    _ ≤ |f b-f a| * (L * |deriv f x|) :=
      mul_le_mul_of_nonneg_left (hd x hx).2.2.2 (abs_nonneg _)
    _ = _ := by ring

/-- A stopping coordinate witnesses contact with a boundary. The derivative
ratio times the requested angular radius cannot exceed that margin. -/
def Stopped (f : ℝ → ℝ) (a b R : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (L : ℝ), 0 < L ∧ L * R ≤ |g b - g a| ∧
  ContinuousOn g (Icc a b) ∧ ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t ∧
    |deriv g t| ≤ L * |deriv f t|

theorem separation {R : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ 0 < deriv f t)
    (hs : Stopped f a b R) :
    R ≤ f b - f a := by
  obtain ⟨g,L,hL,hgap,hg,hg'⟩ := hs
  have hc := comparison hab hf hg (L := L) (fun t ht =>
    ⟨(hd t ht).1,(hg' t ht).1,(hd t ht).2.ne',(hg' t ht).2⟩)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab hf
    (fun t ht => (hd t ht).1.hasDerivAt)
  have hpos : 0 < f b - f a := by
    have hh := (hd x hx).2
    rw [he] at hh
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hab)).mp hh
  rw [abs_of_pos hpos] at hc
  exact le_of_mul_le_mul_left (hgap.trans hc) hL

/-- Orient the final angle increasingly. The result is a genuine interval
in the projected image, with uniform radius provided by the margin test. -/
theorem covers {R : ℝ} (hac : a < c) (hcb : c < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t ∧ 0 < deriv f t)
    (hL : Stopped f a c R) (hR : Stopped f c b R) :
    Icc (f c-R) (f c+R) ⊆ f '' Icc a b := by
  have hl := separation hac (hf.mono (Icc_subset_Icc_right hcb.le))
    (fun t ht => hd t ⟨ht.1,ht.2.trans hcb⟩) hL
  have hr := separation hcb (hf.mono (Icc_subset_Icc_left hac.le))
    (fun t ht => hd t ⟨hac.trans ht.1,ht.2⟩) hR
  apply Subset.trans _ (intermediate_value_Icc (hac.trans hcb).le hf)
  exact Icc_subset_Icc (by linarith) (by linarith)

/-- A cut at the j-th coordinate with inverse-J expansion and polynomial
frame change. R is the desired radius in the last angular coordinate. -/
theorem stop_estimate {K j : ℕ} (hj : j ≤ K) {R : ℝ} {C : ℝ}
    (hC : 0 < C) (hg : ContinuousOn g (Icc a b))
    (hh : 2*C*R ≤ |g b - g a|)
    (h : ∀ t ∈ Ioo a b, DifferentiableAt ℝ g t ∧
      ∃ (M : ℝ) (H : Blocks K), 0 ≤ M ∧
        |deriv g t| ≤ M * H.a j ∧ H.a K = |deriv f t| ∧
          M * H.J j ≤ C * H.J K) : Stopped f a b R := by
  refine ⟨g,2*C,by positivity,hh,hg,?_⟩
  intro t ht
  obtain ⟨hg',M,H,hM,htg,htf,hj'⟩ := h t ht
  refine ⟨hg',htg.trans ?_⟩
  rw [←htf]
  apply le_of_mul_le_mul_right _ (H.Jpos K le_rfl)
  have ha := (cone H K le_rfl).1
  calc
    _ = M*(H.a j*H.J K) := by ring
    _ ≤ M*(2*H.a K*H.J j) := mul_le_mul_of_nonneg_left (expansion H j hj) hM
    _ = 2*H.a K*(M*H.J j) := by ring
    _ ≤ 2*H.a K*(C*H.J K) := mul_le_mul_of_nonneg_left hj' (by positivity)
    _ = _ := by ring

end Bianchi32.Transport

