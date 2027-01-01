module
public import Bianchi51.Standard

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

/-- Complete the reduced numerator and denominator to a determinant-one
matrix. Subtracting a multiple of the first column normalizes the tail. -/
theorem standard_matrix (r : ℚ) :
    ∃ g : Basis2, Standard g ∧ pivot g = r ∧ g.c = r.den := by
  obtain ⟨d,k,he⟩ := r.isCoprime_num_den
  let c := (r.den : ℤ)
  have hc : 0 < c := by unfold c; exact_mod_cast r.den_pos
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  refine ⟨⟨r.num,-k-r.num*(d/c),c,d%c⟩,⟨?_,hc',?_⟩,?_,rfl⟩
  · change r.num*(d%c) - (-k-r.num*(d/c))*c = 1
    change d*r.num+k*c = 1 at he
    linear_combination he + r.num * (Int.emod_add_mul_ediv d c)
  · change (d%c : ℤ) / (c : ℝ) ∈ Icc (0:ℝ) 1
    refine ⟨div_nonneg ?_ hc'.le, (div_le_one hc').mpr ?_⟩
    · exact_mod_cast (Int.emod_nonneg d hc.ne')
    · exact_mod_cast (Int.emod_lt_of_pos d hc).le
  · simp only [pivot,c,Rat.cast_def,Int.cast_natCast]

/-- A bounded-denominator part of Dirichlet's approximants lies in a
finite rectangle of the integer numerator-denominator lattice. -/
private theorem large_approximant {p : ℝ} (hp : Irrational p) (N : ℕ) :
    ∃ r : ℚ, |p-r| < 1 / (r.den:ℝ)^2 ∧ N < r.den := by
  by_contra! h
  let A := {r : ℚ | |p-r| < 1 / (r.den:ℝ)^2}
  let f (r : ℚ) := (r.num,r.den)
  have hi : Function.Injective f := by
    intro r s hrs
    obtain ⟨hnum,hden⟩ := Prod.mk.inj hrs
    rw [← Rat.num_div_den r, ← Rat.num_div_den s,hnum,hden]
  obtain ⟨K,hK⟩ := exists_nat_gt ((|p|+1)*N)
  have hs : f '' A ⊆ Icc (-(K:ℤ)) K ×ˢ Icc (0:ℕ) N := by
    rintro _ ⟨r,hr,rfl⟩
    have hu := h r hr
    refine ⟨?_,⟨Nat.zero_le _,hu⟩⟩
    have h1 : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
    have hd : (0:ℝ) < r.den := zero_lt_one.trans_le h1
    have hb : |p-r| < 1 := lt_of_lt_of_le hr
      ((div_le_one (by positivity)).mpr (one_le_pow₀ h1))
    have hr' : |(r:ℝ)| ≤ |p| + 1 := by
      have hh := abs_sub_le (r:ℝ) p 0
      rw [sub_zero,sub_zero,abs_sub_comm] at hh
      exact hh.trans (by linarith)
    have hnum : |(r.num:ℝ)| ≤ (K:ℝ) := by
      rw [Rat.cast_def,abs_div,abs_of_pos hd] at hr'
      exact ((div_le_iff₀ hd).mp hr').trans
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) (by positivity)).trans hK.le)
    change r.num ∈ Icc (-(K:ℤ)) K
    exact_mod_cast (abs_le.mp hnum)
  exact (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hp)
    (((finite_Icc _ _).prod (finite_Icc _ _)).subset hs |>.of_finite_image hi.injOn)

/-- Standard frames approximate any irrational direction with an error
smaller than their mesh. Compactness fixes a limiting tail ratio. -/
theorem dirichlet_frames {p : ℝ} (hp : Irrational p) :
    ∃ (g : ℕ → Basis2) (D : ℝ), D ∈ Icc (0:ℝ) 1 ∧
      (∀ j, Standard (g j)) ∧ (∀ j, |p-pivot (g j)| < mesh (g j)) ∧
      Tendsto (fun j => mesh (g j)) atTop (𝓝[>] 0) ∧
      Tendsto (fun j => tailRatio (g j)) atTop (𝓝 D) := by
  choose r hr hd using large_approximant hp
  choose g hg hpiv hden using fun n => standard_matrix (r n)
  have hc : Tendsto (fun j => ((g j).c:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop
    intro j
    rw [hden]
    exact_mod_cast (hd j).le
  have hm : Tendsto (fun j => mesh (g j)) atTop (𝓝[>] 0) := by
    simp only [mesh, one_div]
    exact tendsto_inv_atTop_nhdsGT_zero.comp
      ((tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp hc)
  have ha (j : ℕ) : |p-pivot (g j)| < mesh (g j) := by
    rw [hpiv,mesh,hden,Int.cast_natCast]
    exact hr j
  obtain ⟨D,hD,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => tailRatio (g j)) (fun j => (hg j).tail)
  exact ⟨g ∘ φ,D,hD,fun j => hg (φ j),fun j => ha (φ j),hm.comp hφ.tendsto_atTop,ht⟩

end Bianchi51
