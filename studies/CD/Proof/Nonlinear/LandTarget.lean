module
public import Nonlinear.BanDefs

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi51
  Set Filter
open scoped Topology

/-- A one-sided chart bound suffices for the required shear margin. -/
def Landable (p : ℝ) : Prop := 3 < p

theorem landable_nhds : {p | Landable p} ∈ 𝓝 target := by
  apply lt_mem_nhds
  unfold target
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3), Real.sqrt_nonneg 3]

variable {p : ℝ}

private theorem hp_height (p : ℝ) : height (hp p 0) = (p^2 + p + 1)/3 := by
  unfold height hp
  ring

theorem Landable.margin (h : Landable p) :
    9 / 10 < Z (unitDir (hp p 0)) + X (unitDir (hp p 0)) / 2 := by
  have hp0 : 0 < p := lt_trans (by norm_num) h
  have hz : Z (unitDir (hp p 0)) + X (unitDir (hp p 0)) / 2 =
      (3 * (p^2 - 1)) / (2 * (p^2 + p + 1)) := by
    rw [unitDir, hp_height]
    simp only [Z, X, mulW, hp]
    field_simp
    ring
  rw [hz, lt_div_iff₀ (by positivity)]
  unfold Landable at h
  nlinarith [sq_nonneg (p - 3)]

private theorem score_formula (h : Landable p) :
    -5 * X (unitDir (hp p 0)) / 2 - 4 =
      (3 * ((target - p) * (p - 2 + Real.sqrt 3))) / (2 * (p^2 + p + 1)) := by
  have hp0 : 0 < p := lt_trans (by norm_num) h
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [unitDir, hp_height]
  simp only [X, mulW, hp, target]
  field_simp
  nlinarith

theorem Landable.positive (h : Landable p) (hl : p < target) :
    0 < -5 * X (unitDir (hp p 0)) / 2 - 4 := by
  have hp0 : 0 < p := lt_trans (by norm_num) h
  have hs : 0 < p - 2 := by unfold Landable at h; linarith
  rw [score_formula h]
  have ht := sub_pos.mpr hl
  positivity

theorem Landable.negative (h : Landable p) (hr : target < p) :
    -5 * X (unitDir (hp p 0)) / 2 - 4 < 0 := by
  have hp0 : 0 < p := lt_trans (by norm_num) h
  have hs : 0 < p - 2 := by unfold Landable at h; linarith
  rw [score_formula h]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
    (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (by positivity))) (by positivity)

end Nonlinear.Gate
