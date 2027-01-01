module

public import Repeated.RealBase

@[expose] public section

noncomputable section

namespace Repeated

/-! Each complex column is the sum of its real part and i times its imaginary
part. Retaining the larger determinant at each step costs at most a factor two. -/

private theorem choose_column (M : Mat) (j : Fin 4) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      ‖M.det‖ ≤ 2 * ‖(M.updateCol j (fun i => ((M i j * u).re : ℂ))).det‖ := by
  let col (u : ℂ) : Wave := fun i => ((M i j * u).re : ℂ)
  have hc : col 1 + Complex.I • col (-Complex.I) = fun i => M i j := by
    funext i
    simp [col, mul_comm Complex.I, Complex.re_add_im]
  have hd : M.det = (M.updateCol j (col 1)).det +
      Complex.I * (M.updateCol j (col (-Complex.I))).det := by
    rw [← Matrix.det_updateCol_smul, ← Matrix.det_updateCol_add, hc, Matrix.updateCol_eq_self]
  have h := hd ▸ norm_add_le (M.updateCol j (col 1)).det
    (Complex.I * (M.updateCol j (col (-Complex.I))).det)
  rw [norm_mul, Complex.norm_I, one_mul] at h
  rcases le_total ‖(M.updateCol j (col 1)).det‖ ‖(M.updateCol j (col (-Complex.I))).det‖
      with hle | hle
  · exact ⟨-Complex.I, by simp, h.trans ((add_le_add_left hle _).trans_eq (two_mul _).symm)⟩
  · exact ⟨1, norm_one, h.trans ((add_le_add_right hle _).trans_eq (two_mul _).symm)⟩

private def projected (P : Mat) (d : Wave) (s : Finset (Fin 4)) : Mat :=
  Matrix.of fun i j => if j ∈ s then ((P i j * d j).re : ℂ) else P i j

private theorem projected_bound (P : Mat) (s : Finset (Fin 4)) :
    ∃ d : Wave, (∀ i, ‖d i‖ = 1) ∧ ‖P.det‖ ≤ 2 ^ s.card * ‖(projected P d s).det‖ := by
  induction s using Finset.induction_on with
  | empty =>
    have h : projected P 1 ∅ = P := by ext i j; simp [projected]
    exact ⟨1, by simp, by simp [h]⟩
  | @insert j s hj ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨u,hu,hm⟩ := choose_column (projected P d s) j
    have hc : projected P (Function.update d j u) (insert j s) =
        (projected P d s).updateCol j (fun i => (((projected P d s) i j * u).re : ℂ)) := by
      ext i k
      by_cases hk : k = j
      · subst k
        simp [projected, hj]
      · simp [projected, hk]
    refine ⟨Function.update d j u, ?_, ?_⟩
    · intro i
      by_cases hi : i = j
      · subst i
        simpa using hu
      · simpa [hi] using hd i
    · rw [hc, Finset.card_insert_of_notMem hj, pow_succ, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left hm (by positivity))

/-- The four real input axes may be chosen independently, one from each
complex coordinate, preserving at least one sixteenth of the determinant. -/
theorem large_minor (P : Mat) :
    ∃ d : Wave, (∀ i, ‖d i‖ = 1) ∧ ‖P.det‖ ≤ 16 * |(realBlock P d).det| := by
  obtain ⟨d,hd,h⟩ := projected_bound P Finset.univ
  have hc : projected P d Finset.univ = Complex.ofRealHom.mapMatrix (realBlock P d) := by
    ext i j
    simp [projected, realBlock]
  rw [hc, ← RingHom.map_det] at h
  have h16 : (2:ℝ)^4 = 16 := by norm_num
  exact ⟨d,hd,by simpa [h16, Complex.norm_real, Real.norm_eq_abs] using h⟩

end Repeated
