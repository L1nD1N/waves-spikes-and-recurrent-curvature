module
public import Nonlinear.WedgeOrbit

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open Bianchi32 Transition.Curved

/-! Identification with the determinant of the physical quadratic
curvature scalars, including where the Kretschmann scalar is negative. -/

variable (x : Bianchi32.Data) (ε h t ξ : ℝ)

/-- The unscaled Kretschmann and oriented dual scalar pair. -/
def physical :=
  Real.exp (2*chi x ε h t ξ) • scalars (actualJet x ε t ξ)

def physicalWedge :=
  det (deriv (fun u => physical x ε h u ξ) t)
    (deriv (physical x ε h t) ξ)

private def row (χ : ℝ) (q v : Jet) (dχ : ℝ) :=
  Real.exp (2*χ) • variation q v + (Real.exp (2*χ) * (2*dχ)) • scalars q

private theorem row_deriv {q : ℝ → Jet} {χ : ℝ → ℝ} {v : Jet} {dχ s : ℝ}
    (hq : HasDerivAt q v s) (hχ : HasDerivAt χ dχ s) :
    HasDerivAt (fun t => Real.exp (2*χ t) • scalars (q t)) (row (χ s) (q s) v dχ) s := by
  have h : HasDerivAt (fun t => scalars (q t)) (variation (q s) v) s :=
    (scalars_smooth.differentiable one_ne_zero (q s)).hasFDerivAt.comp_hasDerivAt s hq
  apply ((hχ.const_mul 2).exp.smul h).congr_deriv
  rw [row, add_comm]

private theorem row_det (χ : ℝ) (q u v : Jet) (a b : ℝ) (hf : (scalars q).1 ≠ 0) :
    det (row χ q u a) (row χ q v b) =
      (Real.exp (2*χ) * (scalars q).1)^2 * det (response q u a) (response q v b) := by
  simp only [det, row, response, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  field_simp
  ring

private theorem time_row :
    let z := point x ε t ξ
    HasDerivAt (fun u => physical x ε h u ξ) (row (chi x ε h t ξ) (curvatureJet z)
      (fderiv ℝ curvatureJet z (timeVector z)) (timeClock z)) t := by
  have hj := ((jet_smooth (point_admissible x ε t ξ)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (point_time x ε t ξ)
  have hc := ((correction_smooth _).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt t (point_time x ε t ξ)
  simp only [physical, actualJet_eq, chi_eq]
  exact row_deriv hj (((seedChi_deriv x t).const_add h).fun_add hc)

private theorem space_row :
    let z := point x ε t ξ
    let r := -4*param x ε t ξ
    HasDerivAt (physical x ε h t) (row (chi x ε h t ξ) (curvatureJet z)
      (r • fderiv ℝ curvatureJet z pVector) (r*pClock z)) ξ := by
  have hj := ((jet_smooth (point_admissible x ε t ξ)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt ξ (point_space x ε t ξ)
  have hc := ((correction_smooth _).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt ξ (point_space x ε t ξ)
  rw [map_smul] at hj
  rw [map_smul, smul_eq_mul] at hc
  unfold physical
  simp only [actualJet_eq, chi_eq]
  exact row_deriv hj (hc.const_add (h + seedChi x t))

theorem physicalWedge_eq (hf : (scalars (actualJet x ε t ξ)).1 ≠ 0) :
    physicalWedge x ε h t ξ = (physical x ε h t ξ).1 ^ 2 * wedge x ε h t ξ := by
  rw [physicalWedge, (time_row x ε h t ξ).deriv, (space_row x ε h t ξ).deriv,
    wedge, (observation_time x ε t ξ h hf).deriv, (observation_space x ε t ξ h hf).deriv]
  rw [physical, actualJet_eq, Prod.smul_fst, smul_eq_mul]
  rw [actualJet_eq] at hf
  exact row_det _ _ _ _ _ _ hf

theorem physical_rank (hf : (scalars (actualJet x ε t ξ)).1 ≠ 0)
    (hw : wedge x ε h t ξ ≠ 0) : physicalWedge x ε h t ξ ≠ 0 := by
  rw [physicalWedge_eq x ε h t ξ hf]
  exact mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (Real.exp_pos _).ne' hf)) hw

end Nonlinear.Wedge
