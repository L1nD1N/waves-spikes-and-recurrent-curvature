module
public import Bianchi32.QuantControl

@[expose] public section
noncomputable section
namespace Bianchi32.Quant

theorem Guard.step_lower_scalar {q ε d : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) (hd : 1 ≤ d) :
    (1 - (q + 2000 * ε)) * (d + ε) ≤ (d - ε) * (1 - q) := by
  have hL : (1 - (q + 2000 * ε)) * (d + ε) =
      d + ε - (q * d + q * ε + 2000 * ((d + ε) * ε)) := by
    rw [sub_mul, one_mul, add_mul, mul_add q, mul_assoc 2000 ε, mul_comm ε (d + ε)]
  have hR : (d - ε) * (1 - q) = d - ε - (q * d - q * ε) := by
    rw [mul_sub, mul_one, sub_mul, mul_comm d q, mul_comm ε q]
  have h1 : 0 ≤ q * ε := mul_nonneg hq hε.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith only [hd, hε] : 1 ≤ d + ε) hε.le
  rw [one_mul] at h2
  rw [hL, hR]
  linarith only [h1, h2, hε]

theorem Guard.step_upper_scalar {q ε d : ℝ} (hq : q ≤ 1 / 4) (hε : 0 < ε) (hεs : ε ≤ 1 / 1000)
    (hd : 1 ≤ d) :
    (d + ε) * (1 + q) ≤ (1 + (q + 2000 * ε)) * (d - ε) := by
  have hL : (d + ε) * (1 + q) = d + ε + (q * d + q * ε) := by
    rw [mul_add, mul_one, add_mul, mul_comm d q, mul_comm ε q]
  have hR : (1 + (q + 2000 * ε)) * (d - ε) =
      d - ε + (q * d - q * ε + 2000 * ((d - ε) * ε)) := by
    rw [add_mul, one_mul, add_mul, mul_sub q, mul_assoc 2000 ε, mul_comm ε (d - ε)]
  have h1 := mul_le_mul_of_nonneg_right hq hε.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith only [hd, hεs] : (1 / 2 : ℝ) ≤ d - ε) hε.le
  rw [hL, hR]
  linarith only [h1, h2, hε]

theorem Guard.step_cone_scalar {q ε : ℝ} (hε : 0 < ε) (hq : q + 2000 * ε ≤ 1 / 4) :
    q + ε ≤ (q + 2000 * ε) * (1 - ε) := by
  have h1 := mul_le_mul_of_nonneg_right hq hε.le
  rw [mul_sub, mul_one]
  linarith only [h1, hε]

theorem Guard.step_support_scalar {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 < ε) :
    1 - (q + 2000 * ε) ≤ (1 - ε) * (1 - q) := by
  have h1 := mul_le_mul_of_nonneg_left (by linarith only [hq] : 1 - q ≤ 1) hε.le
  rw [mul_one] at h1
  rw [sub_mul, one_mul]
  linarith only [h1, hε]

theorem Guard.step {p : Plan} {e f : Jet} {D q E : ℝ}
    (h : Guard p D q E e) (g : Move p e f)
    (ha : |e.a| ≤ 2000 * D * p.T) (hq : q + 2000 * p.eps ≤ 1 / 4) :
    Guard p D (q + 2000 * p.eps) (E + 2000 * p.eps * p.T) f := by
  obtain ⟨d, hd, hj, ha'⟩ := g.gain
  have hs := g.survive h.past
  have hε : 0 < p.eps := p.eps_pos
  have hεs : p.eps ≤ 1 / 1000 := p.eps_small
  have hDj : 0 ≤ D * e.j := (mul_pos h.dp h.past).le
  refine ⟨⟨h.dp, (by linarith only [h.qp, hε]),
    lt_of_lt_of_le (mul_pos (by linarith only [hεs]) h.past) hs.1,
    ?_, ?_, ?_, ?_⟩, hq, ?_⟩
  · calc (1 - (q + 2000 * p.eps)) * D * f.j
        ≤ (1 - (q + 2000 * p.eps)) * D * ((d + p.eps) * e.j) :=
          mul_le_mul_of_nonneg_left (by rw [add_mul]; linarith only [(abs_le.mp hj).2])
            (mul_nonneg (by linarith only [hq]) h.dp.le)
      _ = (1 - (q + 2000 * p.eps)) * (d + p.eps) * (D * e.j) := by
          rw [mul_assoc (1 - (q + 2000 * p.eps)) D, mul_left_comm D (d + p.eps),
            ← mul_assoc (1 - (q + 2000 * p.eps)) (d + p.eps)]
      _ ≤ (d - p.eps) * (1 - q) * (D * e.j) :=
          mul_le_mul_of_nonneg_right (Guard.step_lower_scalar h.qp hε hd) hDj
      _ = (d - p.eps) * ((1 - q) * D * e.j) := by
          rw [mul_assoc (d - p.eps) (1 - q), ← mul_assoc (1 - q) D]
      _ ≤ (d - p.eps) * |e.a| :=
          mul_le_mul_of_nonneg_left h.lower (by linarith only [hd, hεs])
      _ ≤ |f.a| := by
          rw [sub_mul]
          linarith only [(abs_le.mp ha').1]
  · calc |f.a|
        ≤ (d + p.eps) * |e.a| := by
          rw [add_mul]
          linarith only [(abs_le.mp ha').2]
      _ ≤ (d + p.eps) * ((1 + q) * D * e.j) :=
          mul_le_mul_of_nonneg_left h.upper (by linarith only [hd, hε])
      _ = (d + p.eps) * (1 + q) * (D * e.j) := by
          rw [mul_assoc (1 + q) D, ← mul_assoc (d + p.eps) (1 + q)]
      _ ≤ (1 + (q + 2000 * p.eps)) * (d - p.eps) * (D * e.j) :=
          mul_le_mul_of_nonneg_right (Guard.step_upper_scalar h.safe hε hεs hd) hDj
      _ = (1 + (q + 2000 * p.eps)) * D * ((d - p.eps) * e.j) := by
          rw [mul_assoc (1 + (q + 2000 * p.eps)) (d - p.eps), mul_left_comm (d - p.eps) D,
            ← mul_assoc (1 + (q + 2000 * p.eps)) D]
      _ ≤ (1 + (q + 2000 * p.eps)) * D * f.j :=
          mul_le_mul_of_nonneg_left (by rw [sub_mul]; linarith only [(abs_le.mp hj).1])
            (mul_nonneg (by linarith only [h.qp, hε]) h.dp.le)
  · calc f.b
        ≤ (q + p.eps) * |e.a| := by
          rw [add_mul]
          linarith only [g.residual, h.cone]
      _ ≤ (q + 2000 * p.eps) * (1 - p.eps) * |e.a| :=
          mul_le_mul_of_nonneg_right (Guard.step_cone_scalar hε hq) (abs_nonneg e.a)
      _ = (q + 2000 * p.eps) * ((1 - p.eps) * |e.a|) := mul_assoc _ _ _
      _ ≤ (q + 2000 * p.eps) * |f.a| :=
          mul_le_mul_of_nonneg_left hs.2 (by linarith only [h.qp, hε])
  · have h1 := mul_le_mul_of_nonneg_left ha hε.le
    have h2 : D * (2000 * p.eps * p.T) = p.eps * (2000 * D * p.T) := by
      rw [mul_assoc 2000 p.eps, mul_left_comm D 2000, mul_left_comm D p.eps,
        mul_assoc 2000 D, mul_left_comm p.eps 2000]
    rw [mul_add, h2]
    linarith only [g.residual, h.drift, h1]
  · calc (1 - (q + 2000 * p.eps)) * p.T
        ≤ (1 - p.eps) * (1 - q) * p.T :=
          mul_le_mul_of_nonneg_right (Guard.step_support_scalar h.qp hε) p.T0.le
      _ = (1 - p.eps) * ((1 - q) * p.T) := mul_assoc _ _ _
      _ ≤ (1 - p.eps) * (p.x ^ 6 * e.j) :=
          mul_le_mul_of_nonneg_left h.support (by linarith only [hεs])
      _ = p.x ^ 6 * ((1 - p.eps) * e.j) := mul_left_comm _ _ _
      _ ≤ p.x ^ 6 * f.j :=
          mul_le_mul_of_nonneg_left hs.1 (pow_pos p.x0 6).le

end Bianchi32.Quant
