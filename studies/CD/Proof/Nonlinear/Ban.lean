module
public import Nonlinear.BanDefs

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi51

theorem target_ok : ¬ Ban (base.pt target) := by
  rintro ⟨_,h⟩
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg 3
  norm_num [BanPlane,base,pt,num,den,spin,target] at h
  rcases h with h|h|h|h|h|h|h|h|h|h <;> linarith only [hs,hp,h]

private theorem reflect_spin (x y : ℝ) (i : Wall) : ∃ a b, reflect i (spin x y) = spin a b := by
  cases i
  · exact ⟨y, x, by simp only [reflect,spin,W.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring⟩
  · exact ⟨-x-y, y, by simp only [reflect,spin,W.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring⟩
  · exact ⟨-x, y, by simp only [reflect,spin,W.mk.injEq]; refine ⟨?_,?_,?_⟩ <;> ring⟩

/-- Only incoming reflections are allowed. The missing entries of this
finite transition table are excluded by nonnegativity of squares. -/
theorem ban_step {v : W} {i : Wall} (hb : Ban v) (hi : coord i v < 0) :
    Ban (reflect i v) := by
  obtain ⟨⟨x,y,rfl⟩,hp⟩ := hb
  refine ⟨reflect_spin x y i,?_⟩
  cases i <;> simp only [coord,BanPlane,reflect,spin] at hp hi ⊢
  · rcases hp with h|h|h|h|h|h|h|h|h|h
    · left; linear_combination h
    · (iterate 4 right); left; linear_combination -h
    · (iterate 3 right); left; linear_combination -h
    · (iterate 2 right); left; linear_combination -h
    · right; left; linear_combination -h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]
    · (iterate 6 right); left; linear_combination -h
    · (iterate 9 right); linear_combination h
    · (iterate 8 right); left; linear_combination h
    · (iterate 7 right); left; linear_combination h
  · rcases hp with h|h|h|h|h|h|h|h|h|h
    · right; left; linear_combination h
    · left; linear_combination h
    · (iterate 5 right); left; linear_combination h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]
    · (iterate 4 right); left; linear_combination h
    · (iterate 2 right); left; linear_combination h
    · (iterate 9 right); linear_combination h
    · (iterate 7 right); left; linear_combination -h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]
    · (iterate 6 right); left; linear_combination h
  · rcases hp with h|h|h|h|h|h|h|h|h|h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]
    · (iterate 2 right); left; linear_combination h
    · right; left; linear_combination h
    · (iterate 4 right); left; linear_combination h
    · (iterate 3 right); left; linear_combination h
    · (iterate 5 right); left; linear_combination h
    · (iterate 6 right); left; linear_combination h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]
    · (iterate 8 right); left; linear_combination -h
    · exfalso; linarith only [hi,h,sq_nonneg x,sq_nonneg y]

theorem reg_of_not_ban {g : Basis2} (hg : g.Valid) (hn : ¬ Ban (g.pt target)) :
    Regular (unitDir (g.pt target)) := by
  have hh := g.height_pos hg target
  have hp : ¬ BanPlane (g.pt target) :=
    fun h => hn ⟨⟨g.num target, g.den target, rfl⟩,h⟩
  simp only [BanPlane,not_or] at hp
  obtain ⟨hX,_,_,_,_,_,hm,hu,hv,_⟩ := hp
  refine ⟨?_,?_,?_,?_⟩
  · rw [unitDir,height_mul,inv_mul_cancel₀ hh.ne']
  · rw [unitDir,Co.gram_mulW_left,Co.gram_mulW_right,pt,spin_gram,mul_zero,mul_zero]
  · have he (t : ℝ) (P : W) : X (mulW t P) = t * X P := by
      unfold X mulW
      ring
    rw [unitDir,he]
    exact mul_ne_zero (inv_ne_zero hh.ne') (div_ne_zero (neg_ne_zero.mpr hX) (by norm_num))
  · intro i
    rw [unitDir,coord_mul]
    apply mul_ne_zero (inv_ne_zero hh.ne')
    cases i
    · exact hm
    · exact hu
    · exact hv

end Nonlinear.Gate
