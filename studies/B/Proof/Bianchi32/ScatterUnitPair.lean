module
public import Bianchi32.ScatterUnitReflect

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open BianchiPast (Sector)
open scoped Topology

/-! Pairwise comparison for exact unit directions on the two cuts. -/

variable {q p : State} {i j : Wall} {d e : Data} {L H M B D V A : ℝ} {P Q : W}

def unitError (i : Wall) (d : Data) (M : ℝ) (j : Wall) :=
  coord j (unitVel (pt d M)) - coord j (Co.refP i (unitVel (pt d 0)))

def unitRapid (L M B : ℝ) := 10^7 * Scatter.rapid L M B

def flowLip (L M B : ℝ) := 10^6 + 2 * positionLip M B + Scatter.rapid L M B

theorem unitRapid_formula (L M B : ℝ) :
    unitRapid L M B = 10^38*B^6*(1+M)^2*tiny L := by
  rw [unitRapid,rapid_formula,tiny]
  ring

namespace Scale
variable (s : Scale L H M B)
include s

theorem level_le : L ≤ H := by
  have hh := Real.exp_le_exp.mp s.floor_le
  linarith only [hh]

theorem rapid_floor : 10^31 * tiny L ≤ Scatter.rapid L M B := by
  have hh := one_le_pow₀ (n := 2) (show 1 ≤ 1+M by linarith only [s.horizon])
  have hB := one_le_pow₀ (n := 6) s.inverse
  rw [rapid_formula]
  apply mul_le_mul_of_nonneg_right _ (tiny_pos _).le
  linarith only [one_le_mul_of_one_le_of_one_le hB hh]

theorem rapid_pos : 0 < Scatter.rapid L M B :=
  lt_of_lt_of_le (mul_pos (by norm_num) (tiny_pos _)) s.rapid_floor

theorem position_pos : 0 < positionLip M B := by
  have := s.pos
  have := s.horizon
  unfold positionLip
  positivity

theorem rapid_position : positionLip M B * tiny L ≤ Scatter.rapid L M B := by
  have hm := s.horizon
  have h : 10^17 * (1+M) ≤ 10^31 * (1+M)^2 := by linarith only [hm,sq_nonneg M]
  rw [rapid_formula,positionLip]
  apply mul_le_mul_of_nonneg_right _ (tiny_pos _).le
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ B^6 by positivity)]

theorem rapid_flow : tiny L * flowLip L M B ≤ 4 * Scatter.rapid L M B := by
  unfold flowLip
  linarith only [s.rapid_floor,s.rapid_position,tiny_pos L,
    mul_le_of_le_one_left s.rapid_pos.le (tiny_le_one s.level)]

end Scale

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w

theorem above_in : Above L (walls (pt d 0)) := by
  intro j
  by_cases hj : j = i
  · exact hj.symm ▸ w.active.ge
  exact w.toScale.level_le.trans (w.distant_at w.start j hj)

theorem above_out : Above L (walls (pt d M)) := by
  intro j
  by_cases hj : j = i
  · exact hj.symm ▸ w.clear
  exact w.toScale.level_le.trans (w.distant_at w.stop j hj)

include v h

theorem close_out : Close (flowLip L M B * D) (pt d M) (pt e M) := by
  have hd := h.D0
  have hp := w.toScale.position_pos
  have hr := w.toScale.rapid_pos
  constructor
  · intro j
    have hh := (w.displacement_lip v h j).trans (mul_le_mul_of_nonneg_left (h.upper w.level) hp.le)
    unfold displacement at hh
    rw [sub_sub_sub_comm] at hh
    unfold flowLip
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp (h.close.pos j),hd,mul_nonneg hr.le hd]
  · intro j
    have hh := (w.directional v h j).lip
    have hi := (ideal_est (sector d 0) (sector e 0) h.close i j).lip
    unfold dirError at hh
    rw [sub_sub_sub_comm] at hh
    unfold flowLip
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hh,abs_le.mp hi,hd,mul_nonneg hp.le hd]

theorem unit_directional (hL : 10 ≤ L) (j : Wall) :
    Est D (unitRapid L M B) (unitError i d M j) (unitError i e M j) := by
  have hd := h.D0
  have hh := unit_ideal_est hL (sector d 0) (sector e 0) w.above_in v.above_in h.close i j
  have ho := correction_est hL (sector d M) (sector e M) w.above_out v.above_out
    (w.close_out v h) j
  have ho' := ho.change (E := D) (B := 4*10^6 * Scatter.rapid L M B)
    (by linarith only [w.toScale.rapid_floor,tiny_pos L])
    (by linarith only [mul_le_mul_of_nonneg_right w.toScale.rapid_flow hd])
  have he (f : Data) : unitError i f M j = (coord j (unitVel (pt f M)) - coord j (vel (pt f M))) +
      dirError i f M j - (coord j (Co.refP i (unitVel (pt f 0))) - coord j (ideal i (pt f 0))) := by
    unfold unitError dirError
    ring
  rw [he d,he e]
  exact ((ho'.add (w.directional v h j)).sub hh).mono hd
    (by unfold unitRapid; linarith only [w.toScale.rapid_floor,tiny_pos L])

omit v h in
theorem unit_direction (hL : 10 ≤ L) (j : Wall) :
    |unitError i d M j| ≤ unitRapid L M B :=
  (w.unit_directional w (gap_pair d d) hL j).left

end Window
end Bianchi32.Scatter
