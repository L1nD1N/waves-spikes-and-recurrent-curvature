module
public import Bianchi32.ScatterUnitPair

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open BianchiPast (Sector)
open scoped Topology

/-! Finite differences in exact unit velocity and log positions.
For inputs with equal unit directions the full displacement variation
has an exponential gain, even though their physical velocities differ. -/

variable {q p : State} {i j : Wall} {d e : Data} {L H M B D V : ℝ}

theorem cut_discount (hL : 10 ≤ L) : 2000 * tiny L ≤ 1 := by
  have hh : 3 ≤ Real.exp (L/4) := by linarith only [hL,Real.add_one_le_exp (L/4)]
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hh 8
  rw [← Real.exp_nat_mul,show ((8:ℕ):ℝ)*(L/4) = 2*L by norm_num; ring] at he
  rw [tiny,neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  linarith only [he]

theorem physical_gap (hL : 10 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p))
    (hpos : ∀ j, |coord j (walls q)-coord j (walls p)| ≤ D)
    (hdir : ∀ j, |coord j (unitVel q)-coord j (unitVel p)| ≤ V)
    (hle : V ≤ D) : gap q p ≤ 2*D ∧
      ∀ j, |coord j (vel q)-coord j (vel p)| ≤ V + 2000*tiny L*D := by
  have hc : Close (gap q p) q p := gap_le.mp le_rfl
  have hh (j : Wall) : |coord j (vel q)-coord j (vel p)| ≤ V + 1000*tiny L*gap q p := by
    have he := unitVel_lip (by linarith : 9 ≤ L) hq hp hu hv hc j
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp he,abs_le.mp (hdir j)]
  have hg : gap q p ≤ D + 1000*tiny L*gap q p := by
    apply gap_le.mpr
    exact ⟨fun j => (hpos j).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) (tiny_pos _).le) hc.nonneg)),
      fun j => (hh j).trans (add_le_add_left hle _)⟩
  have hg' : gap q p ≤ 2*D := by
    linarith only [hg,mul_le_mul_of_nonneg_right (cut_discount hL) hc.nonneg]
  exact ⟨hg',fun j => (hh j).trans
    (by linarith only [mul_le_mul_of_nonneg_left hg' (tiny_pos L).le])⟩

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B)
include w v

theorem unit_pair_estimates (hL : 10 ≤ L)
    (hpos : ∀ j, |coord j (walls (pt d 0))-coord j (walls (pt e 0))| ≤ D)
    (hdir : ∀ j, |coord j (unitVel (pt d 0))-coord j (unitVel (pt e 0))| ≤ V)
    (hle : V ≤ D) (j : Wall) :
    |positionError i d M j-positionError i e M j| ≤ positionLip M B * (V+2002*tiny L*D) ∧
    |unitError i d M j-unitError i e M j| ≤ unitRapid L M B * (2*D) := by
  have hd := (abs_nonneg _).trans (hpos .frame1)
  obtain ⟨hc,hh⟩ := physical_gap hL (sector d 0) (sector e 0) w.above_in v.above_in hpos hdir hle
  have h : Pair d e (2*D) (V+2000*tiny L*D) :=
    ⟨gap_le.mp hc,hh,by linarith only [hle,mul_le_mul_of_nonneg_right (cut_discount hL) hd]⟩
  refine ⟨?_,(w.unit_directional v h hL j).lip⟩
  exact (w.pair_estimates v h j).2.1.trans_eq (by unfold budget; ring)

end Window
end Bianchi32.Scatter
