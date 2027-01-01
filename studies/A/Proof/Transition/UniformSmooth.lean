module
public import Transition.UniformSpace
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.Uniform
open Tilt Set Metric

/-! # A compact family of lower order operators

In order, the parameters are U, ε, N, inverse matched clock rate and σ.
The latter is an independent bounded variable even when κ is very small.
The resulting function of the five complex arguments is smooth on a
compact convex product where 1−ε² is separated from zero. -/

abbrev Param := Vec ℂ × ℂ × ℂ × ℂ × ℂ

def box (M : ℝ) : Set Param :=
  closedBall 0 (M+1) ×ˢ closedBall 0 (1/2) ×ˢ closedBall 0 1 ×ˢ
    closedBall 0 2 ×ˢ closedBall 0 2

def formal (p : Param) : Base ℂ := ⟨p.1, 1, p.2.1, p.2.2.1⟩

def family (p : Param) := block (formal p) p.2.2.2.1 p.2.2.2.2

theorem mem_box (M : ℝ) (p : Param) :
    p ∈ box M ↔ ‖p.1‖ ≤ M+1 ∧ ‖p.2.1‖ ≤ 1/2 ∧ ‖p.2.2.1‖ ≤ 1 ∧
      ‖p.2.2.2.1‖ ≤ 2 ∧ ‖p.2.2.2.2‖ ≤ 2 := by
  simp [box, Set.mem_prod, mem_closedBall]

theorem box_compact (M : ℝ) : IsCompact (box M) :=
  (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))))

theorem box_convex (M : ℝ) : Convex ℝ (box M) :=
  (convex_closedBall _ _).prod ((convex_closedBall _ _).prod
    ((convex_closedBall _ _).prod ((convex_closedBall _ _).prod
      (convex_closedBall _ _))))

theorem box_ne (M : ℝ) (p : Param) (hp : p ∈ box M) : 1-p.2.1^2 ≠ 0 := by
  have E := ((mem_box M p).mp hp).2.1
  intro H
  have h := congrArg norm (sub_eq_zero.mp H)
  rw [norm_one, norm_pow] at h
  nlinarith [norm_nonneg p.2.1]

variable {M : ℝ}

private theorem smooth_J {f : Param → Vec ℂ} (hf : ContDiffOn ℂ 1 f (box M)) :
    ContDiffOn ℂ 1 (fun p => J (f p)) (box M) := by
  rw [contDiffOn_pi] at hf ⊢
  intro i
  fin_cases i <;> simp [J] <;> exact hf _

private theorem smooth_dot {f g : Param → Vec ℂ}
    (hf : ContDiffOn ℂ 1 f (box M)) (hg : ContDiffOn ℂ 1 g (box M)) :
    ContDiffOn ℂ 1 (fun p => dot (f p) (g p)) (box M) := by
  rw [contDiffOn_pi] at hf hg
  exact ((((hf 0).mul (hg 0)).add ((hf 1).mul (hg 1))).add
    ((hf 2).mul (hg 2))).add ((hf 3).mul (hg 3))

private theorem smooth_unmix {f : Param → Vec ℂ} (hf : ContDiffOn ℂ 1 f (box M)) :
    ContDiffOn ℂ 1 (fun p => unmix p.2.1 (f p)) (box M) := by
  have hi : ContDiffOn ℂ 1 (fun p : Param => (1-p.2.1^2)⁻¹) (box M) := by
    apply ContDiffOn.inv _ (box_ne M)
    fun_prop
  have h : ContDiffOn ℂ 1 (fun p : Param => -p.2.1) (box M) := by fun_prop
  exact hi.smul (hf.add (h.smul (smooth_J hf)))

private theorem smooth_F (M : ℝ) :
    ContDiffOn ℂ 1 (fun p : Param => F p.1 p.2.2.1) (box M) := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i <;> simp [F] <;> fun_prop

private theorem smooth_Fu (M : ℝ) (x : Vec ℂ) :
    ContDiffOn ℂ 1 (fun p : Param => Fu p.1 p.2.2.1 x) (box M) := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i <;> simp [Fu] <;> fun_prop

private theorem smooth_raw (M : ℝ) (x : Aug ℂ) :
    ContDiffOn ℂ 1 (fun p : Param => (formal p).augLower p.2.2.2.2 x) (box M) := by
  have hu : ContDiffOn ℂ 1 (fun p : Param => p.1) (box M) := by fun_prop
  have he : ContDiffOn ℂ 1 (fun p : Param => p.2.1) (box M) := by fun_prop
  have hs : ContDiffOn ℂ 1 (fun p : Param => p.2.2.2.2) (box M) := by fun_prop
  have hb : ContDiffOn ℂ 1 (fun p : Param => p.2.2.1*x.2.1) (box M) := by fun_prop
  have hn : ContDiffOn ℂ 1 (fun p : Param => 1-p.2.1^2) (box M) := by fun_prop
  have hm := smooth_dot hu hu
  have hd := smooth_dot (hf := hu) (g := fun _ => x.1) contDiffOn_const
  have hj := smooth_dot ((smooth_J hu).add (he.smul hu)) (g := fun _ => x.1) contDiffOn_const
  simp only [Base.augLower, Base.B, Base.M, formal, Base.e, mul_one]
  refine ContDiffOn.prodMk ?_ (ContDiffOn.prodMk ?_ ?_)
  · exact (smooth_unmix (smooth_Fu M x.1)).add
      (hb.smul ((smooth_unmix hu).sub (hs.smul (smooth_unmix (smooth_F M)))))
  · refine ContDiffOn.add ?_ (ContDiffOn.div ?_ hn (box_ne M))
    · fun_prop
    · fun_prop
  · refine ContDiffOn.add ?_ (ContDiffOn.div ?_ hn (box_ne M)) <;> fun_prop

theorem smooth_family (M : ℝ) : ContDiffOn ℂ 1 family (box M) := by
  rw [contDiffOn_clm_apply]
  intro y
  obtain ⟨x,rfl⟩ := pack.surjective y
  simp only [family, block_pack]
  have hr : ContDiffOn ℂ 1 (fun p : Param => p.2.2.2.1) (box M) := by fun_prop
  exact ContDiffOn.continuousLinearMap_comp (LinearMap.toContinuousLinearMap pack.toLinearMap)
    (hr.smul (smooth_raw M x))

end Transition.Uniform
