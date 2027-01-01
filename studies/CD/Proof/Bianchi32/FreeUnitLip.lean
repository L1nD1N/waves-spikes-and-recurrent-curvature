module
public import Bianchi32.FreeUnitBase

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Sector)
open scoped Topology

/-! The radial correction is small in Lipschitz norm as a function
of the log position and the physical direction. -/

variable {q p : State} {L D : ℝ}

def corrX (q : State) := q 0*((rad q*chi q)⁻¹-1)
def corrM (q : State) := (vel q).m*((rad q)⁻¹-1)
def corr (q : State) : W := ⟨corrM q,-(3*corrX q+corrM q)/2,2*corrX q⟩

theorem corr_eq (hq : Radii L q) (i : Wall) :
    coord i (unitVel q) - coord i (vel q) = coord i (corr q) := by
  have hr := hq.rad_pos
  have hc := hq.chi_pos
  cases i <;> simp only [unitVel,vel,ray,zz,coord,corr,corrX,corrM] <;> field_simp <;> ring

theorem Radii.rad_mul (h : Radii L q) :
    1/4 ≤ rad q * chi q ∧ rad q * chi q ≤ 1 ∧ 1-rad q * chi q ≤ 3*tiny L := by
  have hh := mul_le_mul h.lowerR h.lowerC (by norm_num) h.rad_pos.le
  have hu := mul_le_mul h.upperR h.upperC h.chi_pos.le zero_le_one
  have hx := mul_nonneg (sub_nonneg.mpr h.upperR) (sub_nonneg.mpr h.upperC)
  exact ⟨by linarith only [hh],by linarith only [hu],
    by linarith only [h.shortR,h.shortC,hx]⟩

theorem inv_one_bound {r : ℝ} (hr : 1/4 ≤ r) (hr' : r ≤ 1)
    (ht : 1-r ≤ 3*tiny L) : |r⁻¹-1| ≤ 12*tiny L := by
  have hp : 0 < r := by linarith
  have h : r⁻¹-1 = (1-r)/r := by field_simp
  rw [h,abs_div,abs_of_nonneg (sub_nonneg.mpr hr'),abs_of_pos hp,div_le_iff₀ hp]
  linarith only [ht,mul_le_mul_of_nonneg_left hr (tiny_pos L).le]

theorem corr_bounds (hq : Sector q) (hu : Radii L q) :
    |corrX q| ≤ 24*tiny L ∧ |corrM q| ≤ 72*tiny L := by
  have he := tiny_pos L
  have hr := inv_one_bound (show 1/4 ≤ rad q by linarith only [hu.lowerR]) hu.upperR
    (by linarith only [hu.shortR,he] : 1-rad q ≤ 3*tiny L)
  have hc := inv_one_bound hu.rad_mul.1 hu.rad_mul.2.1 hu.rad_mul.2.2
  rw [corrX,corrM,abs_mul,abs_mul]
  constructor
  · exact (mul_le_mul (BianchiPast.coord _ hq.1 0) hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  · exact (mul_le_mul (vel_bound hq .frame1) hr (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem unitVel_error (hL : 10 ≤ L) (hq : Sector q) (hu : Above L (walls q)) (i : Wall) :
    |coord i (unitVel q) - coord i (vel q)| ≤ 10^6 * tiny L := by
  have hr := radii (by linarith : 9 ≤ L) hq hu
  obtain ⟨hx,hm⟩ := corr_bounds hq hr
  rw [corr_eq hr]
  rw [abs_le] at hx hm ⊢
  cases i <;> simp only [coord,corr] <;> constructor <;> linarith only [hx,hm,tiny_pos L]

theorem diff_sq_root {u v : ℝ} (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) :
    |u-v| ≤ |u^2-v^2| := by
  rw [sq_sub_sq,abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [le_abs_self (u+v)])

theorem diff_inv {u v : ℝ} (hu : 1/4 ≤ u) (hv : 1/4 ≤ v) :
    |(u⁻¹-1)-(v⁻¹-1)| ≤ 16*|u-v| := by
  have hp : 0 < u := by linarith
  have hp' : 0 < v := by linarith
  have hh : u⁻¹-v⁻¹ = (v-u)/(u*v) := by field_simp
  rw [sub_sub_sub_cancel_right,hh,abs_div,abs_sub_comm,abs_of_pos (mul_pos hp hp'),
    div_le_iff₀ (mul_pos hp hp')]
  have h := mul_le_mul hu hv (by norm_num) hp.le
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (u-v))]

theorem radius_lip (hL : 9 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) :
    |rad q-rad p| ≤ 4*tiny L*D ∧
    |rad q*chi q - rad p*chi p| ≤ 6*tiny L*D := by
  have a := radii hL hq hu
  have b := radii hL hp hv
  obtain ⟨hm,hb,he,_,_⟩ := small_lip (by linarith : 0 ≤ L) hq hp hu hv hc
  have hr : |rad q - rad p| ≤ 4*tiny L*D := by
    refine (diff_sq_root a.lowerR b.lowerR).trans ?_
    rw [rad_sq hq,rad_sq hp]
    rw [abs_le] at hm hb ⊢
    constructor <;> linarith only [hm,hb]
  have hs : |chi q - chi p| ≤ 2*tiny L*D := by
    refine (diff_sq_root a.lowerC b.lowerC).trans ?_
    rw [chi_sq hq,chi_sq hp]
    rw [abs_le] at he ⊢
    constructor <;> linarith only [he]
  refine ⟨hr,?_⟩
  have h := product_error hr hs
    (show |rad q| ≤ 1 by rw [abs_of_pos a.rad_pos]; exact a.upperR)
    (show |chi p| ≤ 1 by rw [abs_of_pos b.chi_pos]; exact b.upperC)
  linarith only [h]

theorem corr_lip (hL : 9 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) :
    |corrX q - corrX p| ≤ 204*tiny L*D ∧ |corrM q - corrM p| ≤ 396*tiny L*D := by
  have a := radii hL hq hu
  have b := radii hL hp hv
  have ar : 1/4 ≤ rad q := by linarith only [a.lowerR]
  have br : 1/4 ≤ rad p := by linarith only [b.lowerR]
  obtain ⟨hr,hs⟩ := radius_lip hL hq hp hu hv hc
  have hi := inv_one_bound br b.upperR
    (by linarith only [b.shortR,tiny_pos L] : 1-rad p ≤ 3*tiny L)
  have hj := inv_one_bound b.rad_mul.1 b.rad_mul.2.1 b.rad_mul.2.2
  have hn := diff_inv ar br
  have ho := diff_inv a.rad_mul.1 b.rad_mul.1
  have hx : |q 0-p 0| ≤ D := by
    have hh := abs_le.mp (hc.dir .curvature)
    simp only [vel,coord,ray] at hh
    rw [abs_le]
    constructor <;> linarith only [hh]
  constructor
  · have hh := product_error hx ho (BianchiPast.coord _ hq.1 0) hj
    unfold corrX
    linarith only [hh,hs]
  · have hh := product_error (hc.dir .frame1) hn (vel_bound hq .frame1) hi
    simp only [coord] at hh
    unfold corrM
    linarith only [hh,hr]

theorem unitVel_lip (hL : 9 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) (i : Wall) :
    |(coord i (unitVel q)-coord i (vel q)) - (coord i (unitVel p)-coord i (vel p))|
      ≤ 1000*tiny L*D := by
  obtain ⟨hx,hm⟩ := corr_lip hL hq hp hu hv hc
  rw [corr_eq (radii hL hq hu),corr_eq (radii hL hp hv)]
  rw [abs_le] at hx hm ⊢
  cases i <;> simp only [coord,corr] <;> constructor <;> linarith only [hx,hm]

end Bianchi32.Free
