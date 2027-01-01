module
public import Bianchi32.FreeField
public import Bianchi32.FlightBounds
public import Bianchi32.TrueFrameClock

@[expose] public section
noncomputable section
namespace Bianchi32.Flight.TrueFrame
open BianchiZero BianchiPast BianchiAttractor Set Free

/-! For a frame wall the tangential coordinate is a single physical
component. Its change is small throughout the passage. The constraint
then gives the needed lower bound for the normal acceleration. -/

def tangent : Wall → Fin 6
  | .frame1 => 0
  | .frame3 => 1
  | .curvature => 0

def Far (i : Wall) (L : ℝ) (q : State) : Prop :=
  ∀ j : Wall, j ≠ i → L ≤ coord j (walls q)

def err (L : ℝ) := 64 * tiny L

variable {i : Wall} {q : State} {L S a : ℝ}

theorem far_estimates (hi : i ≠ .curvature) (hq : Sector q) (hl : Far i L q) :
    |field q (tangent i)| ≤ err L ∧
    |coord i (Free.drift q)| ≤ err L ∧
    -err L ≤ coord i (accel q) ∧
    12 - err L ≤ coord i (accel q) + coord i (vel q)^2 + 3*q (tangent i)^2 := by
  obtain ⟨hm,hu,hv,_,he⟩ := exact_potentials hq
  have he0 : 0 ≤ ee q := hv.symm ▸ (tiny_pos _).le
  have he1 : ee q ≤ tiny L := hv.trans_le (tiny_anti (hl .curvature (Ne.symm hi)))
  have hr0 : 0 ≤ radial q := by unfold radial; positivity
  have hr1 : radial q ≤ tiny L := by
    rw [he]
    exact (mul_le_of_le_one_left he0 (by linarith only [sq_nonneg (vel q).m, sq_nonneg (q 2)])).trans he1
  have hx := abs_le.mp (BianchiPast.coord _ hq.1 (tangent i))
  have hz := abs_le.mp (vel_bound hq i)
  have hlo := mul_le_mul_of_nonneg_left hx.1 hr0
  have hhi := mul_le_mul_of_nonneg_left hx.2 hr0
  have hvel := mul_le_mul_of_nonneg_left hz.1 hr0
  have hg := hq.1.1
  unfold gauss at hg
  rw [abs_le,abs_le]
  cases i with
  | curvature => exact (hi rfl).elim
  | frame1 =>
    have hb : Bsq q ≤ tiny L := hu.trans_le (tiny_anti (hl .frame3 (by intro h; cases h)))
    simp [tangent, field, coord, Free.drift, accel, vel, ray, err, Bsq, radial]
      at hlo hhi hvel hr0 hr1 hb ⊢
    refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩ <;>
      linarith only [hg,hlo,hhi,hvel,hr0,hr1,hb,sq_nonneg (q 3),sq_nonneg (q 4),
        sq_nonneg (q 5),sq_nonneg (q 2)]
  | frame3 =>
    have hb : q 2 ^ 2 ≤ tiny L := hm.trans_le (tiny_anti (hl .frame1 (by intro h; cases h)))
    simp [tangent, field, coord, Free.drift, accel, vel, ray, err, Bsq, radial]
      at hlo hhi hvel hr0 hr1 ⊢
    refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩ <;>
      linarith only [hg,hlo,hhi,hvel,hr0,hr1,hb,he0,he1,sq_nonneg (q 3),sq_nonneg (q 4),
        sq_nonneg (q 5),sq_nonneg (q 2)]

theorem exit_estimate (hi : i ≠ .curvature) (hq : Sector q) (hl : Above L (walls q)) :
    |coord i (vel q)^2 + 3*q (tangent i)^2 - 12| ≤ err L := by
  obtain ⟨hr,hb,he,_,_,hp,_⟩ := small hq hl
  have hg := hq.1.1
  unfold gauss at hg
  unfold radial at hp
  unfold Bsq at hb
  cases i with
  | curvature => exact (hi rfl).elim
  | frame1 | frame3 =>
    simp only [tangent, vel, coord, ray, err, abs_le]
    constructor <;> linarith only [hg,hr,hb,he,hp,sq_nonneg (q 2),sq_nonneg (q 3),
      sq_nonneg (q 4),sq_nonneg (q 5)]

end Bianchi32.Flight.TrueFrame
