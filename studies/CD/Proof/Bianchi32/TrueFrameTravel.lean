module
public import Bianchi32.TrueFrameScale

@[expose] public section
noncomputable section
namespace Bianchi32.Flight.TrueFrame
open BianchiZero BianchiAttractor Set Filter Free Chamber Passage
open BianchiPast (Sector)
open scoped Topology

/-! The two frame passages have a common proof. With the tangential
component almost constant, the constraint gives a uniform positive lower
bound on normal acceleration whenever the normal velocity is small. -/

def component : Wall → W → ℝ
  | .frame1, P => X P
  | .frame3, P => Z P
  | .curvature, P => X P

variable {i : Wall} {d : Data} {T L a t : ℝ} {Y P : W}

theorem energy (hi : i ≠ .curvature) (hP : Regular P) :
    (coord i P)^2 + 3 * component i P ^ 2 = 12 := by
  have hh := hP.2.1
  rw [gram,hP.1] at hh
  cases i with
  | curvature => exact (hi rfl).elim
  | frame1 | frame3 =>
    simp only [coord,component,X,Z] at hh ⊢
    linear_combination -12*hh

theorem tangent_change (hi : i ≠ .curvature) (ht : 0 ≤ t)
    (hfar : ∀ s ∈ Icc 0 t, Far i L (orbit d.val s)) :
    |orbit d.val t (tangent i) - orbit d.val 0 (tangent i)| ≤ err L * t :=
  scalar_error (fun s => (orbit_path d.val).at_i s (tangent i)) ht
    (fun s hs => (far_estimates hi (sector d s) (hfar s hs)).1)

theorem at_floor (i : Wall) (d : Data) (s : ℝ) :
    0 ≤ coord i (walls (orbit d.val s)) := by
  obtain ⟨hs,ha,hr⟩ := sector d s
  obtain ⟨hm,hu,hv⟩ := walls_nonneg hs hr ha
  cases i
  · exact hm
  · exact hu
  · exact hv

theorem acceleration (hi : i ≠ .curvature) (hP : Regular P) {q : State}
    (hinc : coord i P = -8*a) (hs : Sector q) (hl : Far i L q) (he : err L ≤ a^2)
    (htan : |q (tangent i) - component i P| ≤ 2*a^2)
    (hslow : |coord i (vel q)| ≤ 4*a) : a^2 ≤ coord i (accel q) := by
  have ho := energy hi hP
  rw [hinc] at ho
  have hh := (far_estimates hi hs hl).2.2.2
  have h1 := mul_le_mul (BianchiPast.coord _ hs.1 (tangent i)) htan
    (abs_nonneg _) (by norm_num)
  rw [←abs_mul] at h1
  have h2 := le_trans (le_abs_self _) h1
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hslow 2
  rw [sq_abs] at h3
  linarith only [ho,hh,he,h2,h3,sq_nonneg (q (tangent i) - component i P),sq_nonneg a]

theorem traverse (hi : i ≠ .curvature) (hP : Regular P) (ha : 0 < a)
    (hinc : coord i P = -8*a) (hL : 0 < L) (htime : 12 < a^2 * (L/a))
    (hcut : coord i (walls (orbit d.val 0)) = L)
    (hfar : ∀ s ∈ Icc 0 (duration a L), Far i L (orbit d.val s))
    (he : err L ≤ min a (a^2)) (hb : err L * duration a L ≤ min a (a^2))
    (htan : |orbit d.val 0 (tangent i) - component i P| ≤ a^2) :
    Above L (walls (orbit d.val (duration a L))) ∧
    2*a ≤ coord i (vel (orbit d.val (duration a L))) := by
  have hpos : 0 < err L := mul_pos (by norm_num) (tiny_pos _)
  have heq : a*(L/a) = L := mul_div_cancel₀ _ ha.ne'
  have hdur : 0 < duration a L := by unfold duration; positivity
  obtain ⟨hlo,hup⟩ := travel (Free.vel_deriv i d) (Free.wall_deriv i d)
    ha (div_pos hL ha) htime hpos.le (le_min_iff.mp he).1 (le_min_iff.mp hb).1
    (by rw [heq,hcut]) (at_floor i d) (by
      intro s hs
      have hq := sector d s
      have hl := hfar s hs
      have hh := far_estimates hi hq hl
      refine ⟨vel_bound hq i,hh.2.2.1,?_,by simpa only [add_sub_cancel_left] using hh.2.1⟩
      apply acceleration hi hP hinc hq hl (le_min_iff.mp he).2
      have hc := tangent_change (d := d) (L := L) hi hs.1
        (fun w hw => hfar w ⟨hw.1,hw.2.trans hs.2⟩)
      have hd := (mul_le_mul_of_nonneg_left hs.2 hpos.le).trans (le_min_iff.mp hb).2
      exact (abs_sub_le _ (orbit d.val 0 (tangent i)) _).trans (by linarith only [htan,hc,hd]))
  rw [heq] at hlo
  refine ⟨?_,hup⟩
  intro j
  by_cases hj : j = i
  · subst j; exact hlo
  · exact hfar _ ⟨hdur.le,le_rfl⟩ j hj

end Bianchi32.Flight.TrueFrame
