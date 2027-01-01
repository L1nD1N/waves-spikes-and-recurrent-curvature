module
public import Bianchi32.FreeUnitAngle

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Sector)
open scoped Topology

/-! Exact angular derivative and an exponentially small correction to
the derivative of physical velocity on a smooth arc. -/

variable {f : ℝ → Data} {x L : ℝ}

theorem unitVel_near (hL : 10 ≤ L)
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hu : Above L (walls (orbit (f x).val 0))) :
    ∀ᶠ y in 𝓝 x, Co.unit (unitVel (orbit (f y).val 0)) := by
  filter_upwards [near_above hf hu] with y hy
  have hq := sector (f y) 0
  have hr := radii (by linarith : 9 ≤ L-1) hq hy
  rw [unitVel_signed hq hr]
  refine ⟨(ray_components _ _).1,?_⟩
  rw [(ray_components _ _).2.2.2]
  have hp := hr.rad_pos
  field_simp
  linarith only [rad_eq hq]

theorem coord_unitTangent (f : ℝ → Data) (x : ℝ) (i : Wall) :
    coord i (unitTangent f x) = deriv (unitVelocity f i) x := by
  cases i <;> rfl

theorem unitVelocity_deriv (hL : 10 ≤ L)
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hu : Above L (walls (orbit (f x).val 0))) (i : Wall) :
    deriv (unitVelocity f i) x = alpha f x * coord i (Co.rot (unitVel (orbit (f x).val 0))) := by
  let P (y : ℝ) := unitVel (orbit (f y).val 0)
  have hc := unitVel_near hL hf hu
  have hd (j : Wall) :=
    ((unitVelocity_smooth hL hf hu j).differentiableAt one_ne_zero).hasDerivAt
  have hm := hd .frame1
  have hu' := hd .frame3
  have hv := hd .curvature
  rw [← coord_unitTangent]
  refine alpha_algebra hc.self_of_nhds ?_ ?_ i
  · have hh : HasDerivAt (fun y => height (P y)) (height (unitTangent f x)) x :=
      ((hm.add (hu'.const_mul 2)).div_const 3).add (hv.div_const 2)
    exact hh.unique ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq
      (hc.mono fun _ hy => hy.1))
  · have hh : HasDerivAt (fun y => (P y).m^2+(P y).m*(P y).u+(P y).u^2)
        ((2*(P x).m+(P x).u)*(unitTangent f x).m +
          ((P x).m+2*(P x).u)*(unitTangent f x).u) x := by
      convert! (((hm.pow 2).add (hm.mul hu')).add (hu'.pow 2)) using 1
      simp only [unitTangent,P,unitVelocity,coord,Nat.cast_ofNat,Nat.reduceSub,pow_one]
      ring
    exact hh.unique ((hasDerivAt_const x (9:ℝ)).congr_of_eventuallyEq
      (hc.mono fun _ hy => unit_quad hy))

theorem tiny_weaken (L : ℝ) : tiny (L-1) ≤ 16*tiny L := by
  have ha : Real.exp (1/2) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1/2))
    rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at h
    linarith
  have hb : Real.exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 4*(1/2) by ring, show (4:ℝ) = (4:ℕ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le ha 4).trans (by norm_num)
  rw [tiny,tiny,show (-2:ℝ)*(L-1) = 2+ -2*L by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem alpha_error (hL : 10 ≤ L)
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hu : Above L (walls (orbit (f x).val 0))) (i : Wall) :
    |deriv (velocity f 0 i) x - alpha f x * coord i (Co.rot (unitVel (orbit (f x).val 0)))|
      ≤ 10^6 * tiny L * initialNorm f x := by
  have hcd := unitVelocity_smooth hL hf hu i
  have hcv := velocity_smooth hf (τ:=0) contDiffAt_const i
  have hh : |deriv (unitVelocity f i - velocity f 0 i) x| ≤
      1000*tiny (L-1) * initialNorm f x := by
    refine derivative_bound hf (hcd.sub hcv) ?_
    filter_upwards [near_above hf hu] with y hy
    exact unitVel_lip (by linarith : 9 ≤ L-1) (sector (f y) 0) (sector (f x) 0) hy
      ((near_above hf hu).self_of_nhds) (gap_le.mp le_rfl) i
  have he := ((hcd.differentiableAt one_ne_zero).hasDerivAt.sub
    (hcv.differentiableAt one_ne_zero).hasDerivAt).deriv
  rw [he,unitVelocity_deriv hL hf hu i,abs_sub_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (by linarith only [tiny_weaken L,tiny_pos L]) (initialNorm_nonneg f x))

end Bianchi32.Free
