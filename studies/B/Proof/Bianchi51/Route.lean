module
public import Bianchi51.Ties
public import Bianchi51.Root

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Set

/-! Unfolding between arbitrary interior endpoints.
Following the argument of Bianchi32.ChamberHits and ChamberPath, the
coefficient of the unnormalized forward vector is the common parameter.
Here the prescribed final leg, rather than a distinguished corner, supplies
the negative coordinates for the descent. -/

namespace Route
variable {g h : Basis2} {q p t s C : ℝ}

/-- If a wall separates the current departure from a strict exterior
endpoint, its unique crossing lies strictly between the two times. -/
theorem crossing (ht : t < s) (hd : g.Depart q p t)
    {i : Wall} (hi : coord i (g.leg q p s) < 0) :
    coord i (g.pt p) < 0 ∧ t < g.time q p i ∧ g.time q p i < s := by
  have hd' := hd i
  rw [leg_coord] at hi hd'
  have hn : coord i (g.pt p) < 0 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right ht.le h
    rcases hd' with h|⟨h,_⟩ <;> linarith
  have hp := hd'.resolve_right (fun h => hn.not_ge h.2.le)
  exact ⟨hn,(lt_div_iff_of_neg hn).mpr (by linarith),
    (div_lt_iff_of_neg hn).mpr (by linarith)⟩

/-- Minimize over the separating walls. A second nonpositive coordinate
at contact would give either a tie or a strictly earlier crossing. -/
theorem first (hg : g.Valid) (hgen : Generic q p) (ht : t < s)
    (hd : g.Depart q p t) (hn : ∃ i, coord i (g.leg q p s) < 0) :
    ∃ i, coord i (g.leg q p s) < 0 ∧ coord i (g.pt p) < 0 ∧
      t < g.time q p i ∧ g.time q p i < s ∧
      (∀ j, j ≠ i → 0 < coord j (g.leg q p (g.time q p i))) ∧
      (g.mirror i).Depart q p (g.time q p i) := by
  classical
  let S : Finset Wall := {Wall.frame1, Wall.frame3, Wall.curvature}
  let U := S.filter fun i => coord i (g.leg q p s) < 0
  have hU (i : Wall) : i ∈ U ↔ coord i (g.leg q p s) < 0 := by
    have hm : i ∈ S := by cases i <;> simp [S]
    simp [U,hm]
  have hu : U.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,(hU i).mpr hi⟩
  obtain ⟨i,hui,hle⟩ := Finset.exists_min_image U (g.time q p) hu
  have hi := (hU i).mp hui
  obtain ⟨hneg,hst,hsq⟩ := crossing ht hd hi
  have he := g.leg_eq (q := q) hneg.ne
  have sep (j : Wall) (hne : j ≠ i) :
      0 < coord j (g.leg q p (g.time q p i)) := by
    by_contra! hj
    have hj' := hj.lt_of_ne (hgen.2 g hg i j hne.symm _ he)
    obtain ⟨hnj,_,hji⟩ := crossing hst hd hj'
    apply hji.not_ge
    apply hle
    apply (hU j).mpr
    rw [leg_coord] at hj' ⊢
    linarith [mul_lt_mul_of_neg_right hsq hnj]
  refine ⟨i,hi,hneg,hst,hsq,sep,?_⟩
  intro j
  rw [leg_mirror,(mirrors i _ (g.pt q)).2.2.2 he]
  by_cases hj : j = i
  · subst j
    right
    rw [pt_mirror,(mirrors i _ (g.pt q)).2.1]
    exact ⟨he, neg_pos.mpr hneg⟩
  · exact Or.inl (sep j hj)

theorem flight (hg : g.Valid) (q p C t s : ℝ) :
    joint (mulW C (g.leg q p t)) (unitDir (g.pt p))
      (C*(s-t)*height (g.pt p)) = mulW C (g.leg q p s) := by
  have hh := g.height_pos hg p
  simp only [unitDir,leg,mulW,joint,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem reflect_direction (hg : g.Valid) (p : ℝ) (i : Wall) :
    unitDir (reflect i (unitDir (g.pt p))) = unitDir ((g.mirror i).pt p) := by
  rw [pt_mirror,unitDir.eq_def (g.pt p),reflect_mul,unitDir_mul (inv_ne_zero (g.height_pos hg p).ne')]

theorem step (hg : g.Valid) (hC : 0 < C) (ht : t < s)
    (hr : Regular (unitDir (g.pt p))) {i : Wall} (hi : coord i (g.pt p) < 0)
    (he : coord i (g.leg q p s) = 0)
    (hsep : ∀ j, j ≠ i → 0 < coord j (g.leg q p s)) {Z D : W}
    (hpath : GoodPath (mulW C ((g.mirror i).leg q p s))
      (unitDir ((g.mirror i).pt p)) Z D) :
    GoodPath (mulW C (g.leg q p t)) (unitDir (g.pt p)) Z D := by
  have hh := g.height_pos hg p
  refine GoodPath.hit (t := C*(s-t)*height (g.pt p)) (i := i)
    hr (by have := sub_pos.mpr ht; positivity) ?_ ?_ ?_ ?_
  · rw [unitDir,coord_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hh) hi
  · rw [flight hg,coord_mul,he,mul_zero]
  · intro j hj
    rw [flight hg,coord_mul]
    exact mul_pos hC (hsep j hj)
  · rw [flight hg,reflect_direction hg]
    rw [leg_mirror,(mirrors i _ (g.pt p)).2.2.2 he] at hpath
    exact hpath

theorem descend (F : Basis2 → ℕ)
    (hr : ∀ b : Basis2, b.Valid →
      ((∀ i : Wall, 0 ≤ coord i (b.leg q p s)) → ∀ x, b.pt x = h.pt x) ∧
      ∀ i : Wall, coord i (b.leg q p s) < 0 → F (b.mirror i) < F b)
    (hgen : Generic q p) (hC : 0 < C) {g : Basis2} {t : ℝ} (hg : g.Valid)
    (ht : t < s) (hd : g.Depart q p t) :
    GoodPath (mulW C (g.leg q p t)) (unitDir (g.pt p))
      (mulW C (h.leg q p s)) (unitDir (h.pt p)) := by
  have hreg := hgen.1.regular hg
  by_cases hn : ∀ i, 0 ≤ coord i (g.leg q p s)
  · have he := (hr g hg).1 hn
    have hl : g.leg q p s = h.leg q p s := by rw [leg,leg,he q,he p]
    have hpos := mul_pos (mul_pos hC (sub_pos.mpr ht)) (g.height_pos hg p)
    have hf := GoodPath.free (Y := mulW C (g.leg q p t)) hreg hpos
    rw [flight hg,hl,he p] at hf
    rw [he p]
    exact hf
  push Not at hn
  obtain ⟨i,hi,hneg,hts,hsq,hsep,hd'⟩ := first hg hgen ht hd hn
  exact step hg hC hts hreg hneg (g.leg_eq hneg.ne) hsep
    (descend F hr hgen hC (g.valid_mirror hg i) hsq hd')
termination_by F g
decreasing_by exact (hr g hg).2 i hi

end Route

/-- A generic ray from the base chamber reaches the prescribed interior
endpoint by a finite sequence of ordinary reflections. -/
theorem route {h : Basis2} {q p t s C : ℝ} (hh : h.Valid) (hgen : Generic q p)
    (hC : 0 < C) (ht : t < s) (h0 : Inside (base.leg q p t)) (hin : Inside (h.leg q p s)) :
    GoodPath (mulW C (base.leg q p t)) (unitDir (base.pt p))
      (mulW C (h.leg q p s)) (unitDir (h.pt p)) := by
  obtain ⟨F,hr⟩ := reduction hh hin
  have hb : base.Valid := by norm_num [base,Valid]
  exact Route.descend F hr hgen hC hb ht (fun i => Or.inl (h0 i))

end Bianchi51
