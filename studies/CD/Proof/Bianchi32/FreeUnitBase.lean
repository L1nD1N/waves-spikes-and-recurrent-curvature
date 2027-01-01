module
public import Bianchi32.FreeDifferential
public import Bianchi32.Coframe

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Sector)
open scoped Topology

/-! Exact unit directions in the free region. Both signs of b use the
same smooth formula in physical components, since its sign cancels the
one in H after division by the positive square root chi. -/

def rad (q : State) := Real.sqrt (1-q 2^2-Bsq q)
def chi (q : State) := Real.sqrt (1-ee q)
def unitVel (q : State) : W := ray (q 0/(rad q * chi q)) (zz q/rad q - q 0/(2*rad q*chi q))

def unitVelocity (f : ℝ → Data) (i : Wall) (x : ℝ) :=
  coord i (unitVel (orbit (f x).val 0))

def unitTangent (f : ℝ → Data) (x : ℝ) : W :=
  ⟨deriv (unitVelocity f .frame1) x,deriv (unitVelocity f .frame3) x,
    deriv (unitVelocity f .curvature) x⟩

def alpha (f : ℝ → Data) (x : ℝ) :=
  -gram (unitTangent f x) (Co.rot (unitVel (orbit (f x).val 0)))/3

variable {q : State} {L : ℝ} {d : Data} {T p r u h : ℝ}

theorem rad_sq (hq : Sector q) : rad q^2 = 1-q 2^2-Bsq q := by
  apply Real.sq_sqrt
  linarith only [sphere hq.1 hq.2.1,sq_nonneg (zz q),sq_nonneg (ss q)]

theorem signed_sq (q : State) : signedS q^2 = ss q^2 := by
  unfold signedS
  split <;> simp

theorem rad_eq (hq : Sector q) : rad q^2 = zz q^2/3+signedS q^2 := by
  rw [rad_sq hq,signed_sq]
  linarith only [sphere hq.1 hq.2.1]

theorem chi_sq (hq : Sector q) : chi q^2 = 1-ee q := by
  apply Real.sq_sqrt
  linarith only [hsq hq.2.1,sq_nonneg (hh q)]

theorem chi_eq (hq : Sector q) : chi q = |hh q| := by
  unfold chi
  rw [show 1-ee q = hh q^2 by linarith only [hsq hq.2.1],Real.sqrt_sq_eq_abs]

theorem chi_signed (hq : Sector q) : 2*signedS q*chi q = -q 0 := by
  rw [chi_eq hq,signedS]
  have h := mixed hq.1 hq.2.1
  split
  next hp =>
    have hh' : 0 < hh q := div_pos hp (amp_pos hq.2.1)
    rw [abs_of_pos hh']
    exact h
  next hp =>
    have hh' : hh q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hp) (amp_pos hq.2.1).le
    rw [abs_of_nonpos hh']
    linarith only [h]

theorem tiny_small (hL : 9 ≤ L) : tiny L ≤ 1/16 := by
  rw [tiny,neg_mul,Real.exp_neg,←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*L)])

structure Radii (L : ℝ) (q : State) : Prop where
  lowerR : 1/2 ≤ rad q
  upperR : rad q ≤ 1
  lowerC : 1/2 ≤ chi q
  upperC : chi q ≤ 1
  shortR : 1-rad q ≤ 2*tiny L
  shortC : 1-chi q ≤ tiny L

theorem radii (hL : 9 ≤ L) (hq : Sector q) (hu : Above L (walls q)) : Radii L q := by
  obtain ⟨hm,hb,he,he',_,_,_⟩ := small hq hu
  have ht := tiny_small hL
  have hr := rad_sq hq
  have hc := chi_sq hq
  have hr0 : 0 ≤ rad q := Real.sqrt_nonneg _
  have hc0 : 0 ≤ chi q := Real.sqrt_nonneg _
  have hr1 : rad q ≤ 1 := by
    nlinarith only [hr,hr0,sq_nonneg (q 2),Bsq_pos hq.2.1]
  have hc1 : chi q ≤ 1 := by nlinarith only [hc,hc0,he']
  refine ⟨?_,hr1,?_,hc1,?_,?_⟩
  · nlinarith only [hr,hr0,hm,hb,ht]
  · nlinarith only [hc,hc0,he,ht]
  · nlinarith only [hr,hm,hb,mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  · nlinarith only [hc,he,mul_nonneg hc0 (sub_nonneg.mpr hc1)]

theorem Radii.rad_pos (h : Radii L q) : 0 < rad q := by linarith only [h.lowerR]
theorem Radii.chi_pos (h : Radii L q) : 0 < chi q := by linarith only [h.lowerC]

theorem unitVel_signed (hq : Sector q) (hr : Radii L q) :
    unitVel q = ray (-2*signedS q/rad q) ((zz q + signedS q)/rad q) := by
  have hp := hr.rad_pos
  have hc := hr.chi_pos
  rw [unitVel]
  congr 1
  · field_simp
    linarith only [chi_signed hq]
  · field_simp
    linarith only [chi_signed hq]

theorem unitVel_unit (hL : 10 ≤ L) (hq : Sector q) (hu : Above L (walls q)) :
    Co.unit (unitVel q) := by
  have hr := radii (by linarith : 9 ≤ L) hq hu
  rw [unitVel_signed hq hr]
  refine ⟨(ray_components _ _).1,?_⟩
  rw [(ray_components _ _).2.2.2]
  have hp := hr.rad_pos
  field_simp
  linarith only [rad_eq hq]

theorem unitVel_wave (hL : 10 ≤ L) (hu : Above L (walls (orbit d.val 0)))
    (hRay : RayAt d T p r u h) : unitVel (orbit d.val 0) = wave p := by
  obtain ⟨_,_,w,hw,hz,hs⟩ := hRay
  change signedS (orbit d.val 0) = w * Real.sin p at hs
  have hq := sector d 0
  have hr := radii (by linarith : 9 ≤ L) hq hu
  have he : rad (orbit d.val 0) = w := by
    apply (sq_eq_sq₀ hr.rad_pos.le hw.le).mp
    rw [rad_eq hq,hz,hs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    linear_combination w^2 * Real.sin_sq_add_cos_sq p
  rw [unitVel_signed hq hr,he,hz,hs,wave]
  congr 1 <;> field_simp

end Bianchi32.Free
