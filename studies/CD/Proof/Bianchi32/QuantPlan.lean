module
public import Bianchi32.QuantBase

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


namespace Plan
variable (p : Plan)

theorem a1 : 0 < 1 / p.x := one_div_pos.mpr p.x0
theorem a2 : 1 / p.x ≤ 1 / 16 :=
  one_div_le_one_div_of_le (by norm_num) (by linarith only [p.large])
theorem mass : (1 / p.x)^6*p.T ≤ p.T := by
  exact mul_le_of_le_one_left p.T0.le
    (pow_le_one₀ p.a1.le (by linarith only [p.a2]))

theorem slack : p.x^7 * (1/p.x)^6 = p.x := by
  have := p.x0
  field_simp

def scale : Free.Scale where
  L := p.w
  A := (1/p.x)^6*p.T
  H := 2*p.T
  D := p.w^17
  a := (1/p.x)^6
  B := p.x^7
  cut := by linarith only [p.big]
  horizon := by linarith only [p.T0,p.mass]
  duration := pow_nonneg p.w0.le _
  margin := p.toll
  angle := pow_pos p.a1 _
  inverse := le_trans (by linarith only [p.large]) (single p.x1 (by decide))
  transverse := by rw [p.slack]; linarith only [p.large]
  small := p.basic

theorem scattering : Free.ScatterReady p.scale := by
  constructor
  · change p.x^7*(2*p.w+100*p.x^7) ≤ p.w^17
    have hh := pow_le_pow_left₀ p.x0.le p.le 7
    have hh' : 2*p.w+100*p.x^7 ≤ p.w^8 := by
      refine le_trans ?_ (mul_le p.w1 (show (102:ℝ) ≤ p.w by linarith only [p.big])
        (by decide : 7+1 ≤ 8))
      linarith only [hh,single p.w1 (by decide : 1 ≤ 7)]
    exact (mul_le_mul hh hh' (by have := p.x0; have := p.w0; positivity)
      (pow_nonneg p.w0.le _)).trans (prod p.w1 (by decide))
  · change 100*(p.x^7)^2*Free.tiny p.w ≤ 1
    have hh : Free.tiny p.w ≤ Free.tiny (p.w/2) :=
      Real.exp_le_exp.mpr (by linarith only [p.w0])
    apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
    apply p.decay
    rw [←pow_mul]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.x0.le p.xT _)
      (by norm_num : (0:ℝ) ≤ 100)).trans (mul_le p.T1 (by linarith only [p.huge]) (by decide))

theorem level {O : Set Data} (W : Occ.Window O) (hh : 72*W.C ≤ p.w) :
    Occ.Level W p.T (1/p.x) p.scale.L :=
  ⟨by linarith only [hh,p.wT,W.big],p.a1,p.a2,hh,by
    linarith only [hh,W.big,p.toll,pow_nonneg p.w0.le 17],p.expx⟩

theorem excess : 101 ≤ p.scale.B * p.scale.a := by
  change 101 ≤ p.x^7 * (1/p.x)^6
  rw [p.slack]
  linarith only [p.large]

theorem radius : 1/p.x^21 ≤ p.scale.radius := by
  have ht := p.T0
  have hx := p.x0
  change 1/p.x^21 ≤ (1/p.x)^6*p.T/(10^6 * (p.x^7)^2 * (2*p.T+2))
  field_simp
  linarith only [mul_le_mul_of_nonneg_right p.large ht.le,p.T1]

theorem count {n : ℕ} (h : ((n:ℝ)+1)*p.scale.A ≤ 48*p.scale.H) :
    (n:ℝ)+1 ≤ p.x^7 := by
  apply le_of_mul_le_mul_right _ p.scale.margin_pos
  refine h.trans ?_
  change 48*(2*p.T) ≤ p.x^7*((1/p.x)^6*p.T)
  rw [←mul_assoc (p.x^7),p.slack]
  linarith only [mul_le_mul_of_nonneg_right p.large p.T0.le,p.T0]

theorem ready {d : Data} {s : ℝ} (h : Free.Sample p.scale d s) :
    ∃ k, Free.Chain p.scale (height (walls (orbit d.val s))) (Free.Step p.scale) d s k ∧
      (k:ℝ)+1 ≤ p.x^7 := by
  obtain ⟨k,hk,h⟩ := h.itinerary p.scattering
  exact ⟨k,hk,p.count h⟩

end Plan
end Bianchi32.Quant

