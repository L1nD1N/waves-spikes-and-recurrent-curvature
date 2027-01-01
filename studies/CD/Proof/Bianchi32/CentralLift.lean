module
public import Bianchi32.CentralBase
public import Bianchi32.FreeUnitBase

@[expose] public section
noncomputable section
namespace Bianchi32.Central
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport
open scoped Real Topology

/-! Exact physical identities in the lifted chart. -/

variable {b : Bool} {v y : ℝ} {x : Vec} {c : Center}

open LogVol in
theorem weight_chart (hr : 0 < radSq x) : weight (chart x) = (A x)⁻¹ := by
  have hR : 0 < R x := Real.sqrt_pos.mpr hr
  have hR' : R x ^ 2 = radSq x := Real.sq_sqrt hr.le
  have hm : mass (chart x) = A x ^ 2 := by
    rw [mass_direction, direction_chart, norm_mul, Complex.norm_cos_add_sin_mul_I,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_one, hR']
    simp [chart,radSq]
    ring
  rw [weight,hm,Real.sqrt_sq (A_pos x).le]

open LogVol in
theorem chart_logs (hr : 0 < radSq x) :
    mm (stateOf (chart x)) = x 0 ∧ uu (stateOf (chart x)) = x 1 ∧
      yy (stateOf (chart x)) = x 2 := by
  have hu : (A x)⁻¹ * Real.cosh (x 2) = Real.exp (-x 1) := by
    rw [A, Real.exp_neg]
    have hc := Real.cosh_pos (x 2)
    field_simp
  have hm : (A x)⁻¹ * LogVol.L x = Real.exp (-x 0) := by
    rw [LogVol.L, inv_mul_cancel_left₀ (A_pos x).ne']
  change coords (chart x) 0 = x 0 ∧ coords (chart x) 1 = x 1 ∧ coords (chart x) 2 = x 2
  rw [coords_eq, Central.weight_chart hr]
  simp [chart,hu,hm]

open LogVol in
theorem chart_angle (hr : 0 < radSq x) :
    ∃ r : ℝ, 0 < r ∧ zz (stateOf (chart x)) = √3*r*Real.cos (x 3) ∧
      ss (stateOf (chart x)) = r*Real.sin (x 3) := by
  have h := direction_eq (chart x)
  rw [direction_chart] at h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp [←Complex.ofReal_cos,←Complex.ofReal_sin] at h₁ h₂
  refine ⟨weight (chart x) * R x,mul_pos (weight_pos _) (Real.sqrt_pos.mpr hr),?_,?_⟩
  · rw [div_eq_iff (show √3 ≠ 0 by positivity)] at h₁
    rw [h₁]
    ring
  · rw [h₂]
    ring

theorem decode_walls (b : Bool) (hm : 1 ≤ x 0) (hu : 1 ≤ x 1) (hv : 0 < x 2) :
    walls (orbit (decode b x).val 0) = ⟨x 0,x 1,x 2⟩ := by
  rw [orbit_zero]
  obtain ⟨h₁,h₂,h₃⟩ := chart_logs (radius_pos (x := liftCoords b x) hm hu)
  change walls (stateOf (LogVol.chart (liftCoords b x))) = _
  rw [walls,h₁,h₂,LogVol.vv_eq,h₃]
  cases b <;> simp [liftCoords, rapid_cosh hv]

theorem decode_sign (b : Bool) (hv : 0 < x 2) :
    orbit (decode b x).val 0 3 ≠ 0 ∧ (0 < orbit (decode b x).val 0 3 ↔ b = true) := by
  have he : orbit (decode b x).val 0 3 =
      weight (decode b x).val * Real.sinh (liftCoords b x 2) := by
    rw [orbit_zero]
    rfl
  rw [he]
  have hw := weight_pos (decode b x).val
  have hy := Real.sinh_pos_iff.mpr (rapid_pos hv)
  cases b
  · have hn := mul_neg_of_pos_of_neg hw (neg_neg_of_pos hy)
    simpa [liftCoords] using And.intro hn.ne hn.not_gt
  · have hp := mul_pos hw hy
    simpa [liftCoords] using And.intro hp.ne' hp

theorem decode_ray (b : Bool) (hm : 1 ≤ Occ.centerMap c 0) (hu : 1 ≤ Occ.centerMap c 1)
    (hv : 0 < Occ.centerMap c 2) :
    RayAt (decode b (Occ.centerMap c)) 1 (c 0) (c 1) (c 2) (c 3) := by
  obtain ⟨hn,hb⟩ := decode_sign b hv
  obtain ⟨r,hr,hz,hs⟩ := chart_angle (radius_pos (x := liftCoords b (Occ.centerMap c)) hm hu)
  refine ⟨?_,hn,r,hr,?_,?_⟩
  · rw [decode_walls b hm hu hv]
    simp [Occ.centerMap,mulW]
  · rw [orbit_zero]
    change zz (stateOf (LogVol.chart (liftCoords b (Occ.centerMap c)))) = _
    rw [hz]
    cases b <;> simp [liftCoords,Occ.centerMap]
  · simp only [hb]
    rw [orbit_zero]
    change (if b = true then ss (stateOf (LogVol.chart (liftCoords b (Occ.centerMap c))))
      else -ss (stateOf (LogVol.chart (liftCoords b (Occ.centerMap c))))) = _
    rw [hs]
    cases b <;> simp [liftCoords,Occ.centerMap]

open Free in
theorem unitVel_wave {d : Data} {T p r u h : ℝ} (hu : Above 9 (walls (orbit d.val 0)))
    (hRay : RayAt d T p r u h) : unitVel (orbit d.val 0) = wave p := by
  obtain ⟨_,_,w,hw,hz,hs⟩ := hRay
  change signedS (orbit d.val 0) = w * Real.sin p at hs
  have hq := sector d 0
  have hr := radii le_rfl hq hu
  have he : rad (orbit d.val 0) = w := by
    apply (sq_eq_sq₀ hr.rad_pos.le hw.le).mp
    rw [rad_eq hq,hz,hs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination w^2 * Real.sin_sq_add_cos_sq p
  rw [unitVel_signed hq hr,he,hz,hs,wave]
  congr 1 <;> field_simp

end Bianchi32.Central
