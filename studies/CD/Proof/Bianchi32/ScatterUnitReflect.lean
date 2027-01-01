module
public import Bianchi32.Scatter
public import Bianchi32.FreeUnit

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber Transport
open BianchiPast (Sector)
open scoped Topology

/-! The finite-cut physical velocity and its exact null projection
give nearby normalized reflections, also in divided differences. -/

variable {q p : State} {i j : Wall} {d e : Data} {L H M B D V A : ℝ} {P Q : W}

theorem unit_reflection_height (h : Co.unit P) (i : Wall) :
    1/3 ≤ height (reflect i P) := by
  have hm : P.m+2*P.u ≤ 6 := by
    nlinarith only [unit_quad h,sq_nonneg P.m,sq_nonneg (P.m+2*P.u-6)]
  have he := h.1
  cases i <;> simp only [height,reflect] at he ⊢ <;> linarith only [he,hm]

theorem correction_est (hL : 10 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) (j : Wall) :
    Est D (10^6 * tiny L) (coord j (unitVel q)-coord j (vel q))
      (coord j (unitVel p)-coord j (vel p)) := by
  refine ⟨unitVel_error hL hq hu j,unitVel_error hL hp hv j,?_⟩
  exact (unitVel_lip (by linarith : 9 ≤ L) hq hp hu hv hc j).trans
    (by linarith only [mul_nonneg (tiny_pos L).le hc.nonneg])

theorem reflected_est (hd : 0 ≤ D)
    (h : ∀ j, Est D A (coord j P) (coord j Q)) (i j : Wall) :
    Est D (3*A) (coord j (reflect i P)) (coord j (reflect i Q)) := by
  have ha := (h .frame1).nonneg
  cases i <;> cases j
  · exact (h .frame1).neg.mono hd (by linarith)
  · exact ((h .frame3).add (h .frame1)).mono hd (by linarith)
  · exact (h .curvature).mono hd (by linarith)
  · exact ((h .frame1).add (h .frame3)).mono hd (by linarith)
  · exact (h .frame3).neg.mono hd (by linarith)
  · exact ((h .curvature).add ((h .frame3).scale 2)).mono hd (by norm_num; linarith)
  · exact (h .frame1).mono hd (by linarith)
  · exact ((h .frame3).add ((h .curvature).scale 2)).mono hd (by norm_num; linarith)
  · exact (h .curvature).neg.mono hd (by linarith)

theorem height_est (hd : 0 ≤ D) (h : ∀ j, Est D A (coord j P) (coord j Q)) :
    Est D (2*A) (height P) (height Q) := by
  have ha := (h .frame1).nonneg
  simp only [height,div_eq_inv_mul]
  exact ((((h .frame1).add ((h .frame3).scale 2)).scale 3⁻¹).add
    ((h .curvature).scale 2⁻¹)).mono hd (by norm_num; linarith)

theorem minus_coord (P Q : W) (j : Wall) :
    coord j (Co.minus P Q) = coord j P - coord j Q := by cases j <;> rfl

theorem minus_reflect (P Q : W) (i : Wall) :
    reflect i (Co.minus P Q) = Co.minus (reflect i P) (reflect i Q) := by
  cases i <;> simp [Co.minus,reflect] <;> ring_nf <;> simp

theorem normalized_corr (U P : W) (hu : 1/3 ≤ height U) (hp : 1/3 ≤ height P) (j : Wall) :
    coord j (unitDir U) - coord j (unitDir P) =
      (coord j (Co.minus U P) - (height (Co.minus U P) * (height P)⁻¹) * coord j P) *
      (height U)⁻¹ := by
  have hs : height (Co.minus U P) = height U - height P := by
    simp only [Co.minus,height]; ring
  have ht (Q : W) : coord j (unitDir Q) = (height Q)⁻¹ * coord j Q := by cases j <;> rfl
  have hu' : 0 < height U := by linarith
  have hp' : 0 < height P := by linarith
  rw [ht,ht,minus_coord,hs]
  field_simp
  ring

theorem physical_inverse (hq : Sector q) (hp : Sector p) (hc : Close D q p) (i : Wall) :
    Est D 1000 (height (reflect i (vel q)))⁻¹ (height (reflect i (vel p)))⁻¹ := by
  have hh := height_est hc.nonneg (reflected_est hc.nonneg (vel_est hq hp hc) i)
  exact hh.inv (by norm_num : (0:ℝ) < 3) (by linarith [reflection_height hq i])
    (by linarith [reflection_height hp i]) (by norm_num) (by norm_num) hc.nonneg

theorem ideal_est (hq : Sector q) (hp : Sector p) (hc : Close D q p) (i j : Wall) :
    Est D (10^5) (coord j (ideal i q)) (coord j (ideal i p)) := by
  have hh := (physical_inverse hq hp hc i).mul (reflected_est hc.nonneg (vel_est hq hp hc) i j)
  cases j <;> exact hh.mono hc.nonneg (by norm_num)

theorem unit_ideal_est (hL : 10 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) (i j : Wall) :
    Est D (10^24*tiny L)
      (coord j (Co.refP i (unitVel q)) - coord j (ideal i q))
      (coord j (Co.refP i (unitVel p)) - coord j (ideal i p)) := by
  have hd := hc.nonneg
  have ht := tiny_le_one (by linarith : 0 ≤ L)
  have he := correction_est hL hq hp hu hv hc
  have hh (j : Wall) : Est D (10^7) (coord j (unitVel q)) (coord j (unitVel p)) := by
    have hh := (he j).add (vel_est hq hp hc j)
    simp only [sub_add_cancel] at hh
    exact hh.mono hd (by linarith only [ht])
  have ha := unit_reflection_height (unitVel_unit hL hq hu) i
  have hb := unit_reflection_height (unitVel_unit hL hp hv) i
  have hg := height_est hd (reflected_est hd hh i)
  have hg' := hg.inv (by norm_num : (0:ℝ) < 3) (by linarith only [ha]) (by linarith only [hb])
    (by norm_num : (3:ℝ) ≤ 10^9) (by norm_num) hd
  have hh' (k : Wall) : Est D (10^6 * tiny L) (coord k (Co.minus (unitVel q) (vel q)))
      (coord k (Co.minus (unitVel p) (vel p))) := by
    rw [minus_coord,minus_coord]; exact he k
  have hh'' := reflected_est hd hh' i
  simp only [minus_reflect] at hh''
  have hs := ((height_est hd hh'').mul (physical_inverse hq hp hc i)).mul
    (reflected_est hd (vel_est hq hp hc) i j)
  rw [Co.refP,Co.refP,ideal,ideal,normalized_corr _ _ ha (reflection_height hq i),
    normalized_corr _ _ hb (reflection_height hp i)]
  exact (((hh'' j).sub hs).mul hg').mono hd (by linarith only [tiny_pos L])

end Bianchi32.Scatter
