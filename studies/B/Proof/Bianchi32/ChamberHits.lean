module
public import Bianchi32.ChamberGeneric

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber.Basis2
open Set Filter Transport Aim
open scoped Topology

variable {g : Basis2} {q p t : ℝ}

/-- The parameter t is the coefficient of the *unnormalized* forward
vector. Thus all the matrices use exactly the same flight parameter. -/
def leg (g : Basis2) (q p t : ℝ) := joint (g.pt q) (g.pt p) t

def Depart (g : Basis2) (q p t : ℝ) : Prop :=
  ∀ i, 0 < coord i (g.leg q p t) ∨ (coord i (g.leg q p t) = 0 ∧ 0 < coord i (g.pt p))

def time (g : Basis2) (q p : ℝ) (i : Wall) := -coord i (g.pt q) / coord i (g.pt p)

theorem leg_coord (g : Basis2) (i : Wall) (q p t : ℝ) :
    coord i (g.leg q p t) = coord i (g.pt q) + t*coord i (g.pt p) :=
  coord_joint i _ _ _

theorem leg_mirror (g : Basis2) (i : Wall) (q p t : ℝ) :
    (g.mirror i).leg q p t = reflect i (g.leg q p t) := by
  simp only [leg,pt_mirror,reflect_joint]

theorem leg_eq (g : Basis2) {i : Wall} (h : coord i (g.pt p) ≠ 0) :
    coord i (g.leg q p (g.time q p i)) = 0 := by
  rw [leg_coord,time,div_mul_cancel₀ _ h,add_neg_cancel]

theorem leg_no_tie (hg : g.Valid) (hgen : Nonquad q) (hq : q < -2)
    {i j : Wall} (hi : g.tip i < 0) (hne : j ≠ i)
    (h : coord i (g.leg q (focus q) t) = 0) :
    coord j (g.leg q (focus q) t) ≠ 0 := by
  intro h'
  have hn : q ≠ 0 := by linarith
  have hh (l : Wall) (hl : coord l (g.leg q (focus q) t) = 0) :
      (q^2-t)*coord l (g.pt q) = -t*(1+q^2)*g.tip l := by
    have hu := g.through_tip l hn
    rw [coord_joint] at hu
    rw [leg_coord] at hl
    linear_combination q^2 * hl - t * hu
  have hqp : t ≠ q^2 := by
    intro ht
    have ht' := g.through_tip i hn
    rw [ht,leg] at h
    rw [h] at ht'
    exact (mul_ne_zero (show (1:ℝ)+q^2 ≠ 0 by positivity)
      (show (g.tip i:ℝ) ≠ 0 by exact_mod_cast hi.ne)) ht'.symm
  apply hgen.separation hg hi hne
  apply mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hqp))
  linear_combination (g.tip i:ℝ)*hh j h' - (g.tip j:ℝ)*hh i h

private theorem to_negative (hq : q < -2) (ht : t < q^2)
    (hs : g.Depart q (focus q) t)
    {i : Wall} (hi : g.tip i < 0) :
    coord i (g.pt (focus q)) < 0 ∧
    t < g.time q (focus q) i ∧ g.time q (focus q) i < q^2 := by
  have hn := g.through_tip i (show q ≠ 0 by linarith)
  rw [coord_joint] at hn
  have hp := hn.trans_lt (mul_neg_of_pos_of_neg (by positivity)
    (show (g.tip i:ℝ) < 0 by exact_mod_cast hi))
  have hs' := hs i
  rw [leg_coord] at hs'
  have hl : coord i (g.pt (focus q)) < 0 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_right ht.le h
    rcases hs' with h|⟨h,_⟩ <;> linarith
  have hu := hs'.resolve_right (fun h => hl.not_ge h.2.le)
  exact ⟨hl, (lt_div_iff_of_neg hl).mpr (by linarith),
    (div_lt_iff_of_neg hl).mpr (by linarith)⟩

private theorem to_nonnegative (hq : q < -2)
    (hs : g.Depart q (focus q) t) {s : ℝ} (hts : t < s) (hsq : s < q^2)
    {i : Wall} (hi : 0 ≤ g.tip i) :
    0 < coord i (g.leg q (focus q) s) := by
  have hn := g.through_tip i (show q ≠ 0 by linarith)
  rw [coord_joint] at hn
  have hp := hn.ge.trans' (mul_nonneg (by positivity)
    (show (0:ℝ) ≤ g.tip i by exact_mod_cast hi))
  have hs' := hs i
  rw [leg_coord] at hs' ⊢
  rcases lt_or_ge (coord i (g.pt (focus q))) 0 with hl|hl
  · linarith [mul_lt_mul_of_neg_right hsq hl]
  · rcases hs' with h|⟨h,h'⟩
    · linarith [mul_le_mul_of_nonneg_right hts.le hl]
    · linarith [mul_lt_mul_of_pos_right hts h']

/-- The first negative target coordinate met along the chord gives a
simple hit. Genericity only has to be tested at the backward endpoint. -/
theorem first_hit (hg : g.Valid) (hgen : Nonquad q) (hq : q < -2)
    (ht : t < q^2) (hs : g.Depart q (focus q) t) (hn : ∃ i, g.tip i < 0) :
    ∃ i, g.tip i < 0 ∧ coord i (g.pt (focus q)) < 0 ∧
      t < g.time q (focus q) i ∧ g.time q (focus q) i < q^2 ∧
      (∀ j, j ≠ i → 0 < coord j (g.leg q (focus q) (g.time q (focus q) i))) ∧
      (g.mirror i).Depart q (focus q) (g.time q (focus q) i) := by
  classical
  let S : Finset Wall := {Wall.frame1, Wall.frame3, Wall.curvature}
  let U := S.filter fun i => g.tip i < 0
  have hU (i : Wall) : i ∈ U ↔ g.tip i < 0 := by
    have hm : i ∈ S := by cases i <;> simp [S]
    simp [U,hm]
  have hu : U.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,(hU i).mpr hi⟩
  obtain ⟨i,hui,hle⟩ := Finset.exists_min_image U (g.time q (focus q)) hu
  have hi := (hU i).mp hui
  obtain ⟨hneg,hst,hsq⟩ := to_negative hq ht hs hi
  have he := g.leg_eq (q := q) hneg.ne
  have sep (j : Wall) (hne : j ≠ i) :
      0 < coord j (g.leg q (focus q) (g.time q (focus q) i)) := by
    rcases lt_or_ge (g.tip j) 0 with hj|hj
    · have hnj := (to_negative hq ht hs hj).1
      refine lt_of_le_of_ne ?_ (Ne.symm (leg_no_tie hg hgen hq hi hne he))
      have hh := mul_le_mul_of_nonpos_right (hle j ((hU j).mpr hj)) hnj.le
      have hh' := g.leg_eq (q := q) hnj.ne
      rw [leg_coord] at hh' ⊢
      linarith
    · exact to_nonnegative hq hs hst hsq hj
  refine ⟨i,hi,hneg,hst,hsq,sep,?_⟩
  intro j
  rw [leg_mirror,(mirrors i _ (g.pt q)).2.2.2 he]
  by_cases hj : j = i
  · subst j
    right
    rw [pt_mirror,(mirrors i _ (g.pt q)).2.1]
    exact ⟨he, neg_pos.mpr hneg⟩
  · exact Or.inl (sep j hj)

end Bianchi32.Chamber.Basis2
