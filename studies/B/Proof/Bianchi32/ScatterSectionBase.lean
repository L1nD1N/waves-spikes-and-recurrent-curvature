module
public import Bianchi32.QuantUnits
public import Bianchi32.QuantJet
public import Bianchi32.CentralJet

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Scale invariance of the section coframe and sharp support bounds.
The two projective components u,v are unchanged under common scaling
of position and its derivative. No lower bound on the angle between
the incoming and backward null endpoints is used. -/

variable {P Q Y U : W} {a T : ℝ}

theorem section_inner (hp : unit P) (hq : unit Q) :
    0 ≤ gram Q P ∧ gram Q P ≤ 2 ∧ |gram (rot Q) P| ≤ √3 := by
  have hh := gram_rot_lagrange P Q
  rw [hp.1,hp.2,hq.1,hq.2,show gram Q (rot P) = -gram (rot Q) P by
    rw [gram_rot_skew,neg_neg]] at hh
  have hr : (gram (rot Q) P)^2 + 3*(1-gram Q P)^2 = 3 := by
    linarith only [hh]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hr,sq_nonneg (gram (rot Q) P),sq_nonneg (gram Q P)]
  · nlinarith only [hr,sq_nonneg (gram (rot Q) P),sq_nonneg (2-gram Q P)]
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linarith only [hr,sq_nonneg (1-gram Q P)]

theorem section_J_scale (T : ℝ) (Y P : W) : J (mulW T Y) P = T*J Y P :=
  gram_mulW_left T Y P

theorem section_eta_scale (hT : T ≠ 0) (Y P U : W) :
    eta (mulW T Y) P (mulW T U) = eta Y P U := by
  rw [eta,gram_mulW_left,section_J_scale,mul_div_mul_left _ _ hT]
  rfl

theorem section_back_scale (hT : T ≠ 0) (Y P : W) :
    back (mulW T Y) P = T * back Y P := by
  rw [back,back,gram_mulW_left,gram_mulW_right,section_J_scale,
    mul_left_comm (2:ℝ) T,mul_div_mul_left _ _ hT,mul_div_assoc]

theorem section_transv_scale (hT : T ≠ 0) (Y P U : W) :
    transv (mulW T Y) P (mulW T U) = T * transv Y P U := by
  rw [transv,transv,section_eta_scale hT,gram_mulW_left,gram_mulW_left]
  ring

theorem section_beta_scale (hT : T ≠ 0) (Y P U : W) (a : ℝ) :
    beta (mulW T Y) P (mulW T U) a = beta Y P U a := by
  rw [beta,beta,section_transv_scale hT,section_back_scale hT,section_J_scale,
    mul_assoc T (back Y P),←mul_sub,mul_div_mul_left _ _ hT]

theorem section_horizontal (p q l h m b a : ℝ) :
    height (Central.sectionU p q l h m b a) = 0 := by
  simp only [Central.sectionU,height_plus,height_mulW,height_rot,height_minus,
    (unit_wave p).1,(unit_wave q).1]
  ring

end Bianchi32.Quant
