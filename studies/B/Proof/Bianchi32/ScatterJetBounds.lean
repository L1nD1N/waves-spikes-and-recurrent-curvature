module
public import Bianchi32.QuantJet
public import Bianchi32.ScatterUnit

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real

/-! Scattering constants at the quantitative plan's wall time.
There is ample room between the polynomial position costs and the
error scale used for the jet comparison. -/

namespace Plan
variable (p : Plan)

theorem scatter_cut : 10 ≤ p.w := by linarith only [p.big]

theorem scatter_small {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ p.T^30) :
    a * Free.tiny p.w ≤ 1 := by
  have hh : Free.tiny p.w ≤ Free.tiny (p.w/2) :=
    Real.exp_le_exp.mpr (by linarith only [p.w0])
  exact (mul_le_mul_of_nonneg_left hh ha).trans (p.decay hb)

theorem scatter_time : 12*p.scale.D + 2*p.w ≤ p.w^400 := by
  change 12*p.w^17+2*p.w ≤ p.w^400
  refine le_trans ?_ (mul_le p.w1 (show 14 ≤ p.w by linarith only [p.big]) (by decide : 17+1 ≤ 400))
  linarith only [single p.w1 (by decide : 1 ≤ 17)]

theorem scatter_position : Scatter.positionLip p.scale.D p.scale.B * 101 ≤ p.w^400 := by
  have hw := p.w0
  have hx := p.x0
  have hh := pow_le_pow_left₀ p.x0.le p.le 42
  have hs : 1+p.w^17 ≤ p.w^18 :=
    (show 1+p.w^17 ≤ 2*p.w^17 by linarith only [one_le_pow₀ (n := 17) p.w1]).trans
      (mul_le p.w1 p.w2 (by decide))
  change 10^17*(p.x^7)^6*(1+p.w^17)*101 ≤ p.w^400
  rw [← pow_mul]
  calc
    _ ≤ p.w*p.w^42*p.w^18*p.w := by
      have ha : 10^17 ≤ p.w := by linarith only [p.big]
      have hb : 101 ≤ p.w := by linarith only [p.big]
      gcongr
    _ = p.w^62 := by ring
    _ ≤ p.w^400 := power p.w1 (by decide)

theorem scatter_rapid : p.T^3 * Scatter.unitRapid p.w p.scale.D p.scale.B ≤ 1 := by
  have ht := p.T0
  have hw := p.w0
  have hx := p.x0
  have hh : p.x^42 ≤ p.T := p.xp (by decide)
  have he : 10^38 ≤ p.T := by linarith only [p.huge]
  have hs : 1+p.w^17 ≤ p.T^2 := by
    refine le_trans ?_ (mul_le p.T1 (show 2 ≤ p.T by linarith only [p.huge]) (by decide : 1+1 ≤ 2))
    rw [pow_one]
    linarith only [p.T1,p.wp (by decide : 17 ≤ 10000)]
  rw [Scatter.unitRapid_formula]
  change p.T^3 * (10^38*(p.x^7)^6*(1+p.w^17)^2*Free.tiny p.w) ≤ 1
  rw [← pow_mul,← mul_assoc]
  apply p.scatter_small (by positivity)
  calc
    _ ≤ p.T^3 * (p.T*p.T*(p.T^2)^2) := by gcongr
    _ = p.T^9 := by ring
    _ ≤ p.T^30 := power p.T1 (by decide)

theorem scatter_nonneg : 0 ≤ Scatter.unitRapid p.w p.scale.D p.scale.B := by
  rw [Scatter.unitRapid_formula]
  have := Free.tiny_pos p.w
  positivity

theorem scatter_dir : Scatter.unitRapid p.w p.scale.D p.scale.B ≤ p.w^400 / p.T := by
  rw [le_div_iff₀ p.T0,mul_comm]
  exact ((mul_le_mul_of_nonneg_right (single p.T1 (by decide)) p.scatter_nonneg).trans
    p.scatter_rapid).trans (one_le_pow₀ p.w1)

theorem scatter_ang : Scatter.unitRapid p.w p.scale.D p.scale.B * (p.x^51*p.T) ≤
    p.w^400 / p.T := by
  rw [le_div_iff₀ p.T0,mul_assoc,mul_comm]
  have hh : p.x^51*p.T*p.T ≤ p.T^3 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.xp (by decide)) p.T0.le)
      p.T0.le).trans_eq (by ring)
  exact ((mul_le_mul_of_nonneg_right hh p.scatter_nonneg).trans p.scatter_rapid).trans
    (one_le_pow₀ p.w1)

theorem scatter_discount : Free.tiny p.w * (p.x^51*p.T) ≤ 1 := by
  have ht := p.T0
  have hx := p.x0
  rw [mul_comm]
  apply p.scatter_small (by positivity)
  exact (mul_le_mul_of_nonneg_right (p.xp (by decide)) ht.le).trans
    ((show p.T*p.T = p.T^2 by ring).trans_le (power p.T1 (by decide)))

end Plan
end Bianchi32.Quant
