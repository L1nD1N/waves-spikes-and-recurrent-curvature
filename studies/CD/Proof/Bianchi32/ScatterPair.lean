module
public import Bianchi32.ScatterGap

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Simultaneous bounds on two values and their divided difference.
The scale D is allowed to be zero. Every estimate is an inequality on
finite differences, so no regularity of a parameterization is assumed. -/

structure Est (D A x y : ℝ) : Prop where
  left : |x| ≤ A
  right : |y| ≤ A
  lip : |x-y| ≤ A*D

namespace Est
variable {D E A B C x y u v : ℝ}

theorem nonneg (h : Est D A x y) : 0 ≤ A := (abs_nonneg _).trans h.left

theorem mono (h : Est D A x y) (hd : 0 ≤ D) (hab : A ≤ B) : Est D B x y :=
  ⟨h.left.trans hab,h.right.trans hab,h.lip.trans (mul_le_mul_of_nonneg_right hab hd)⟩

theorem change (h : Est D A x y) (hab : A ≤ B) (hde : A*D ≤ B*E) : Est E B x y :=
  ⟨h.left.trans hab,h.right.trans hab,h.lip.trans hde⟩

theorem enlarge (h : Est D A x y) (he : D ≤ E) : Est E A x y :=
  h.change le_rfl (mul_le_mul_of_nonneg_left he h.nonneg)

theorem const (hd : 0 ≤ D) (x : ℝ) : Est D |x| x x :=
  ⟨le_rfl,le_rfl,by rw [sub_self,abs_zero]; positivity⟩

theorem neg (h : Est D A x y) : Est D A (-x) (-y) := by
  refine ⟨by simpa using h.left,by simpa using h.right,?_⟩
  rw [neg_sub_neg,abs_sub_comm]
  exact h.lip

theorem add (h : Est D A x y) (h' : Est D B u v) : Est D (A+B) (x+u) (y+v) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add h.left h'.left),
    (abs_add_le _ _).trans (add_le_add h.right h'.right),?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h.lip h'.lip)

theorem sub (h : Est D A x y) (h' : Est D B u v) : Est D (A+B) (x-u) (y-v) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem shift (h : Est D A x y) (hd : 0 ≤ D) (c : ℝ) :
    Est D (A+|c|) (x+c) (y+c) := h.add (const hd c)

theorem mul (h : Est D A x y) (h' : Est D B u v) : Est D (2*A*B) (x*u) (y*v) := by
  have hh : A*B ≤ 2*A*B := by linarith only [mul_nonneg h.nonneg h'.nonneg]
  refine ⟨?_,?_,(product_error h.lip h'.lip h.left h'.right).trans_eq (by ring)⟩
  · rw [abs_mul]
    exact (mul_le_mul h.left h'.left (abs_nonneg _) h.nonneg).trans hh
  · rw [abs_mul]
    exact (mul_le_mul h.right h'.right (abs_nonneg _) h.nonneg).trans hh

theorem sq (h : Est D A x y) : Est D (2*A*A) (x^2) (y^2) := by
  simpa only [pow_two] using h.mul h

theorem scale (h : Est D A x y) (c : ℝ) : Est D (|c| * A) (c*x) (c*y) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.left (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.right (abs_nonneg _)
  · rw [←mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.lip (abs_nonneg _)

theorem inv (h : Est D A x y) (hb : 0 < B) (hx : 1 ≤ B*x) (hy : 1 ≤ B*y)
    (hc : B ≤ C) (hc' : A*B^2 ≤ C) (hd : 0 ≤ D) : Est D C x⁻¹ y⁻¹ := by
  have hp : 0 < x := pos_of_mul_pos_right (zero_lt_one.trans_le hx) hb.le
  have hq : 0 < y := pos_of_mul_pos_right (zero_lt_one.trans_le hy) hb.le
  have hr : x⁻¹ ≤ B := (inv_le_iff_one_le_mul₀ hp).mpr hx
  have hs : y⁻¹ ≤ B := (inv_le_iff_one_le_mul₀ hq).mpr hy
  refine ⟨by rw [abs_of_pos (by positivity)]; exact hr.trans hc,
    by rw [abs_of_pos (by positivity)]; exact hs.trans hc,?_⟩
  rw [show x⁻¹-y⁻¹ = (y-x)*(x⁻¹*y⁻¹) by field_simp,
    abs_mul,abs_sub_comm,abs_of_pos (by positivity : 0 < x⁻¹*y⁻¹)]
  have he := mul_le_mul h.lip (mul_le_mul hr hs (by positivity) hb.le) (by positivity)
    (mul_nonneg h.nonneg hd)
  exact he.trans ((show A*D*(B*B) = A*B^2*D by ring).trans_le
    (mul_le_mul_of_nonneg_right hc' hd))

theorem inv_unit (h : Est D A x y) (hd : 0 ≤ D) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ha : 1 ≤ A) : Est D A x⁻¹ y⁻¹ :=
  h.inv (show (0:ℝ) < 1 by norm_num) (by simpa) (by simpa) ha (by simp) hd

theorem root (h : Est D A x y) (hb : 0 < B)
    (hx : 1 ≤ B * Real.sqrt x) (hy : 1 ≤ B * Real.sqrt y)
    (hx' : Real.sqrt x ≤ C) (hy' : Real.sqrt y ≤ C) (hc : A*B ≤ C) (hd : 0 ≤ D) :
    Est D C (Real.sqrt x) (Real.sqrt y) := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hx) hb.le
  have hq := pos_of_mul_pos_right (zero_lt_one.trans_le hy) hb.le
  refine ⟨by rwa [abs_of_pos hp],by rwa [abs_of_pos hq],?_⟩
  have hh : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x-y := by
    rw [sub_mul, mul_add, mul_add,←pow_two,←pow_two (Real.sqrt y),
      Real.sq_sqrt (Real.sqrt_pos.mp hp).le,Real.sq_sqrt (Real.sqrt_pos.mp hq).le]
    ring
  have hl := h.lip
  rw [←hh,abs_mul,abs_of_pos (add_pos hp hq)] at hl
  have hu : 1 ≤ B*(Real.sqrt x + Real.sqrt y) := by
    linarith only [hx,hy]
  linarith only [mul_le_mul_of_nonneg_right hc hd,mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_left hu (abs_nonneg (Real.sqrt x - Real.sqrt y))]

end Est

variable {q p : State} {D : ℝ}

theorem coordinate_est (hq : Sector q) (hp : Sector p) (hc : Close D q p) :
    Est D 2 (q 0) (p 0) ∧ Est D 2 (q 1) (p 1) := by
  have hd := hc.nonneg
  exact ⟨⟨BianchiPast.coord _ hq.1 _,BianchiPast.coord _ hp.1 _,by linarith [(coords hc).1]⟩,
    ⟨BianchiPast.coord _ hq.1 _,BianchiPast.coord _ hp.1 _,by linarith [(coords hc).2]⟩⟩

theorem vel_est (hq : Sector q) (hp : Sector p) (hc : Close D q p) (i : Wall) :
    Est D 6 (coord i (vel q)) (coord i (vel p)) :=
  ⟨vel_bound hq _,vel_bound hp _,by linarith only [hc.nonneg,hc.dir i]⟩

theorem potentials (hq : Sector q) (hp : Sector p) (hc : Close D q p) :
    Est D 2 (q 2^2) (p 2^2) ∧ Est D 2 (Bsq q) (Bsq p) ∧
    Est D 2 (ee q) (ee p) ∧ Est D 4 (q 5^2) (p 5^2) ∧ Est D 5 (radial q) (radial p) := by
  obtain ⟨hm,hb,he,ha,hr⟩ := small_lip le_rfl hq hp (floor hq) (floor hp) hc
  have hh {q : State} (h : Sector q) := small h (floor h)
  have hq' := hh hq
  have hp' := hh hp
  simp only [tiny,mul_zero,Real.exp_zero,mul_one] at hq' hp' hm hb he ha hr
  have hbq := Bsq_pos hq.2.1
  have hbp := Bsq_pos hp.2.1
  refine ⟨⟨?_,?_,hm⟩,⟨?_,?_,hb⟩,⟨?_,?_,he⟩,⟨?_,?_,ha⟩,⟨?_,?_,hr⟩⟩ <;>
    rw [abs_le] <;> constructor <;> linarith [sq_nonneg (q 2),sq_nonneg (p 2),
      sq_nonneg (q 5),sq_nonneg (p 5)]

end Bianchi32.Scatter
