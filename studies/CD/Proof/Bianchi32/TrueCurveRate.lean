module
public import Bianchi32.TrueCurveGeometry

@[expose] public section
noncomputable section
namespace Bianchi32.TrueCurve
open BianchiZero BianchiAttractor Set Filter Free Chamber
open BianchiPast (Path Sector)
open scoped Topology

/-! The coordinate v need not be increasing when n² is large. Adding a
bounded multiple of x gives a clock with positive speed on the outgoing
part of the passage. The assumption on the outgoing x is used only for
this estimate, through the constraint x² E ≤ 4 n². -/

variable {P : W} {q : State}

structure Control (P : W) (a C η : ℝ) : Prop where
  a_pos : 0 < a
  C_pos : 0 < C
  margin : 0 < η
  branch : X P < -1-2*a
  speed : ∀ q : State, Sector q → -1-2*a ≤ q 0 → loss P q < η →
    a ≤ dv q + C * field q 0

theorem control (hP : Regular P) (hi : coord .curvature P < 0)
    (hx : X (outgoing P) ≠ 0) : ∃ a C η, Control P a C η := by
  let a := min ((-1-X P)/4) ((1+X (outgoing P))/4)
  have hlo := incident hP hi
  have hhi := exiting hP hi
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have hbr : X P < -1-2*a := by
    have hh : a ≤ (-1-X P)/4 := min_le_left _ _
    linarith
  have hgt : 2*a < 1+X (outgoing P) := by
    have hh : a ≤ (1+X (outgoing P))/4 := min_le_right _ _
    linarith
  let d := X (outgoing P)^2 / 2
  have hd : 0 < d := div_pos (sq_pos_of_ne_zero hx) (by norm_num)
  let A := {q : State | 2*a < 1+q 0} ∩ {q : State | d < q 0^2}
  have hA : IsOpen A := (isOpen_lt continuous_const
    (continuous_const.add (continuous_apply 0))).inter
      (isOpen_lt continuous_const ((continuous_apply 0).pow 2))
  obtain ⟨δ,hδ,hn⟩ := near_exit hP hbr hA (by
    intro q he _
    change 2*a < 1+q 0 ∧ d < q 0^2
    rw [he]
    exact ⟨hgt,by unfold d; linarith [sq_pos_of_ne_zero hx]⟩)
  let s := min (δ/2) (d*a/4)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  let C := (4+2*a)/(4*s)
  have hC : 0 < C := by unfold C; positivity
  let η := min (δ/2) (a/(8*C))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  refine ⟨a,C,η,ha,hC,hη,hbr,?_⟩
  intro q hq hqa hqη
  obtain ⟨hl,hu⟩ := lt_min_iff.mp hqη
  have hp : passive q < a/(8*C) :=
    lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hu
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 8*C)).mp hp
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos hq.2.1).le
  have hh : 2*a ≤ dv q + C*(4*q 4^2) := by
    rcases lt_or_ge (q 4^2) s with h|h
    · obtain ⟨hr,hm⟩ := lt_min_iff.mp h
      have hh := hn q hq.1 hqa (by linarith only [hl,hr])
      have h1 : 2*a < 1+q 0 := hh.1
      have h2 : d < q 0^2 := hh.2
      have h3 := (mul_le_mul_of_nonneg_right h2.le he).trans (wall_control hq)
      have h4 : ee q < a := lt_of_mul_lt_mul_left (by linarith only [hm,h3]) hd.le
      unfold dv
      linarith only [h1,h4,mul_nonneg hC.le (sq_nonneg (q 4))]
    · have h1 : -2 ≤ q 0 := (abs_le.mp (BianchiPast.coord _ hq.1 0)).1
      have h2 : ee q ≤ 1 := by linarith only [hsq hq.2.1,sq_nonneg (hh q)]
      have h3 : C*(4*s) = 4+2*a := div_mul_cancel₀ _ (by positivity)
      unfold dv
      linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h hC.le]
  linarith only [hh,hsmall,mul_le_mul_of_nonneg_left (x_rate hq.1) hC.le]

end Bianchi32.TrueCurve
