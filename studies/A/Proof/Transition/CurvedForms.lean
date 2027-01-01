module
public import Transition.CurvedBase

@[expose] public section
noncomputable section
namespace Transition.Curved

/-! The three scalar contractions on the full space of symmetric pairs.
At a diagonal base point the direction is still an arbitrary pair of
symmetric matrices. Off-diagonal entries drop out after differentiation. -/

private theorem square_smooth : ContDiff ℝ 1 square := by
  unfold square
  fun_prop

private theorem inner_smooth {A B : Pair → Sym} (ha : ContDiff ℝ 1 A)
    (hb : ContDiff ℝ 1 B) : ContDiff ℝ 1 (fun p => inner (A p) (B p)) := by
  unfold inner Weyl.dot
  fun_prop

theorem forms_smooth : ContDiff ℝ 1 forms := by
  have he : ContDiff ℝ 1 (fun p : Pair => p.1) := by fun_prop
  have hb : ContDiff ℝ 1 (fun p : Pair => p.2) := by fun_prop
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact contDiff_const.mul ((inner_smooth he he).sub (inner_smooth hb hb))
  · exact contDiff_const.mul (inner_smooth he hb)
  · exact (contDiff_const.mul (inner_smooth (square_smooth.comp he) hb)).sub
      (inner_smooth (square_smooth.comp hb) hb)

theorem forms_diag (E B : Weyl.Triple) :
    forms ((E,0),(B,0)) = (Weyl.K E B, Weyl.P E B, Weyl.R E B) := by
  simp [forms, inner, square, Weyl.K, Weyl.P, Weyl.R, Weyl.dot, sq]

variable {A B : ℝ → Sym} {u v : Sym} {x : ℝ}

private theorem inner_deriv (ha : HasDerivAt A u x) (hb : HasDerivAt B v x)
    (ha₀ : (A x).2 = 0) (hb₀ : (B x).2 = 0) :
    HasDerivAt (fun s => inner (A s) (B s))
      (Weyl.dot u.1 (B x).1 + Weyl.dot (A x).1 v.1) x := by
  apply ((Weyl.dot_deriv ha.fst hb.fst).fun_add
    ((Weyl.dot_deriv ha.snd hb.snd).const_mul 2)).congr_deriv
  simp [ha₀, hb₀, Weyl.dot]

private theorem inner_square_deriv (ha : HasDerivAt A u x) (hb : HasDerivAt B v x)
    (ha₀ : (A x).2 = 0) (hb₀ : (B x).2 = 0) :
    HasDerivAt (fun s => inner (square (A s)) (B s))
      (Weyl.dot (u.1*(A x).1 + (A x).1*u.1) (B x).1 +
        Weyl.dot ((A x).1*(A x).1) v.1) x := by
  have hs := (square_smooth.differentiable one_ne_zero (A x)).hasFDerivAt.comp_hasDerivAt x ha
  have ha₁ : HasDerivAt (fun t => (A t).1.1) u.1.1 x := ha.fst.fst
  have ha₂ : HasDerivAt (fun t => (A t).1.2.1) u.1.2.1 x := ha.fst.snd.fst
  have ha₃ : HasDerivAt (fun t => (A t).1.2.2) u.1.2.2 x := ha.fst.snd.snd
  have hu : HasDerivAt (fun t => (A t).2.1) u.2.1 x := ha.snd.fst
  have hv : HasDerivAt (fun t => (A t).2.2.1) u.2.2.1 x := ha.snd.snd.fst
  have hw : HasDerivAt (fun t => (A t).2.2.2) u.2.2.2 x := ha.snd.snd.snd
  have he : HasDerivAt (fun s => (square (A s)).1)
      (u.1*(A x).1 + (A x).1*u.1) x := by
    apply ((((ha₁.pow 2).fun_add (hv.pow 2)).fun_add (hw.pow 2)).prodMk
      ((((ha₂.pow 2).fun_add (hw.pow 2)).fun_add (hu.pow 2)).prodMk
       (((ha₃.pow 2).fun_add (hu.pow 2)).fun_add (hv.pow 2)))).congr_deriv
    ext <;> simp [ha₀] <;> ring
  have hz : (square (A x)).2 = 0 := by simp [square, ha₀]
  apply (inner_deriv hs hb hz hb₀).congr_deriv
  have hs₁ : HasDerivAt (fun s => (square (A s)).1) (fderiv ℝ square (A x) u).1 x := hs.fst
  rw [hs₁.unique he]
  simp [Function.comp_apply, square, ha₀, sq, Weyl.dot]

private theorem forms_deriv (ha : HasDerivAt A u x) (hb : HasDerivAt B v x)
    (ha₀ : (A x).2 = 0) (hb₀ : (B x).2 = 0) :
    HasDerivAt (fun s => forms (A s, B s))
      (Weyl.K₁ (A x).1 (B x).1 u.1 v.1, Weyl.P₁ (A x).1 (B x).1 u.1 v.1,
        Weyl.R₁ (A x).1 (B x).1 u.1 v.1) x := by
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · apply (((inner_deriv ha ha ha₀ ha₀).fun_sub
      (inner_deriv hb hb hb₀ hb₀)).const_mul 8).congr_deriv
    simp only [Weyl.K₁, Weyl.dot]
    ring
  · exact (inner_deriv ha hb ha₀ hb₀).const_mul 16
  · apply (((inner_square_deriv ha hb ha₀ hb₀).const_mul 3).fun_sub
      (inner_square_deriv hb hb hb₀ hb₀)).congr_deriv
    simp [Weyl.R₁, Weyl.dot]
    ring

/-- All twelve components of the direction are free. -/
theorem forms_slope (E B : Weyl.Triple) (v : Pair) :
    fderiv ℝ forms ((E,0),(B,0)) v =
      (Weyl.K₁ E B v.1.1 v.2.1, Weyl.P₁ E B v.1.1 v.2.1, Weyl.R₁ E B v.1.1 v.2.1) := by
  let c : ℝ → Pair := fun t => ((E,0),(B,0)) + t • v
  have hc : HasDerivAt c v 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add
      (((E,0),(B,0)) : Pair)
  have he : c 0 = ((E,0),(B,0)) := by simp [c]
  have h := (forms_smooth.differentiable one_ne_zero (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
  have hd := forms_deriv hc.fst hc.snd (by simp [he]) (by simp [he])
  simpa only [he] using h.unique hd

end Transition.Curved
