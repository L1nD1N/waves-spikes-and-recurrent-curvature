module
public import Bianchi32.TrueCurveRate
public import Bianchi32.TrueFrameTravel

@[expose] public section
noncomputable section
namespace Bianchi32.TrueCurve
open BianchiZero BianchiAttractor Set Filter Free Chamber Flight.Passage Flight.TrueFrame
open BianchiPast (Path Sector)
open scoped Topology

/-! A deterministic observation time for the full system. The first
third forces the trajectory away from its incoming endpoint by the lower
bound v ≥ 0. In the last two thirds the corrected clock v + C x gains
at least twice the incoming cut height. -/

variable {P : W} {q : State} {a L C η t : ℝ} {d : Data}

theorem far_rates (hs : Sector q) (hl : Far .curvature L q) :
    passive q ≤ err L ∧ |rate q| ≤ err L ∧ -err L ≤ field q 0 := by
  have hh := passive_bound hs (hl .frame1 (by intro h; cases h))
    (hl .frame3 (by intro h; cases h))
  unfold err
  have hp := tiny_pos L
  refine ⟨by linarith only [hh,hp],?_,?_⟩
  · linarith only [rate_bound hs.1,hh,hp]
  · linarith only [x_rate hs.1,hh,hp,sq_nonneg (q 4)]

theorem loss_bound (P : W) (ht : 0 ≤ t)
    (hfar : ∀ s ∈ Icc 0 t, Far .curvature L (orbit d.val s)) :
    loss P (orbit d.val t) ≤ err L + err L * t +
      |slope (orbit d.val 0 0) (orbit d.val 0 1) - slope (X P) (Z P)| := by
  have hh := scalar_error (slope_deriv (orbit_path d.val)) ht
    (fun s hs => (far_rates (sector d s) (hfar s hs)).2.1)
  have he := (far_rates (sector d t) (hfar t ⟨ht,le_rfl⟩)).1
  unfold loss
  rw [add_assoc (err L)]
  exact add_le_add he ((abs_sub_le _ (slope (orbit d.val 0 0) (orbit d.val 0 1)) _).trans
    (add_le_add_left hh _))

theorem late_branch (ha : 0 < a) (hL : 0 < L)
    (hcut : vv (orbit d.val 0) = L)
    (hfar : ∀ s ∈ Icc 0 (duration a L), Far .curvature L (orbit d.val s))
    (hb : err L * duration a L ≤ a) :
    ∀ t ∈ Icc (L/a) (duration a L), -1-2*a ≤ orbit d.val t 0 := by
  have hS := div_pos hL ha
  have heq : a*(L/a) = L := mul_div_cancel₀ _ ha.ne'
  obtain ⟨s,hs,hs'⟩ := secant (fun y => derivV (orbit_path d.val) (sector d y).2.1) hS
  have hh : -a ≤ dv (orbit d.val s) := by
    apply le_of_mul_le_mul_right _ hS
    have h0 : 0 ≤ vv (orbit d.val (L/a)) := at_floor .curvature d _
    linarith only [hcut,heq,hs',h0]
  have h1 : -1-a ≤ orbit d.val s 0 := by
    have hp : 0 ≤ ee (orbit d.val s) := div_nonneg
      (sq_nonneg _) (Bsq_pos (sector d s).2.1).le
    unfold dv at hh
    linarith only [hh,hp,ha]
  intro t ht
  have hst := hs.2.trans_le ht.1
  obtain ⟨w,hw,hw'⟩ := secant (fun y => (orbit_path d.val).at_i y 0) hst
  have h2 := (far_rates (sector d w)
    (hfar w ⟨(hs.1.trans hw.1).le,hw.2.le.trans ht.2⟩)).2.2
  have h3 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hst.le)
  have he : 0 ≤ err L := mul_nonneg (by norm_num) (tiny_pos _).le
  have h4 := (mul_le_mul_of_nonneg_left
    (show t-s ≤ duration a L by linarith only [hs.1,ht.2]) he).trans hb
  linarith only [h1,h3,h4,hw']

theorem traverse (h : Control P a C η) (hL : 0 < L) (hC : 4*C ≤ L)
    (hcut : vv (orbit d.val 0) = L)
    (hfar : ∀ s ∈ Icc 0 (duration a L), Far .curvature L (orbit d.val s))
    (hb : err L * duration a L ≤ a)
    (hl : err L + err L * duration a L +
      |slope (orbit d.val 0 0) (orbit d.val 0 1) - slope (X P) (Z P)| < η) :
    Above L (walls (orbit d.val (duration a L))) ∧
    -1-2*a ≤ orbit d.val (duration a L) 0 := by
  have hS := div_pos hL h.a_pos
  have hT : L/a < duration a L := by unfold duration; linarith
  have heq : a*(L/a) = L := mul_div_cancel₀ _ h.a_pos.ne'
  have hlate := late_branch h.a_pos hL hcut hfar hb
  obtain ⟨w,hw,hw'⟩ := secant (fun y =>
    (derivV (orbit_path d.val) (sector d y).2.1).add
      (((orbit_path d.val).at_i y 0).const_mul C)) hT
  have hw0 : 0 ≤ w := (hS.trans hw.1).le
  have hlw : loss P (orbit d.val w) < η := by
    have hr := loss_bound (d := d) (L := L) P hw0 (fun s hs => hfar s ⟨hs.1,hs.2.trans hw.2.le⟩)
    have he : 0 ≤ err L := mul_nonneg (by norm_num) (tiny_pos _).le
    exact hr.trans_lt (by linarith only [hl,mul_le_mul_of_nonneg_left hw.2.le he])
  have speed := h.speed _ (sector d w) (hlate w ⟨hw.1.le,hw.2.le⟩) hlw
  have hh := mul_le_mul_of_nonneg_right speed (sub_nonneg.mpr hT.le)
  have he : a*(duration a L - L/a) = 2*L := by
    unfold duration
    linarith only [heq]
  have h0 : 0 ≤ vv (orbit d.val (L/a)) := at_floor .curvature d _
  have hx0 := (abs_le.mp (BianchiPast.coord _ (sector d (L/a)).1 0)).1
  have hxT := (abs_le.mp (BianchiPast.coord _ (sector d (duration a L)).1 0)).2
  have hf := hfar _ ⟨(hS.trans hT).le,le_rfl⟩
  refine ⟨?_,hlate _ ⟨hT.le,le_rfl⟩⟩
  intro i
  by_cases hi : i = .curvature
  · subst i
    change L ≤ vv (orbit d.val (duration a L))
    simp only [Pi.add_apply] at hw'
    linarith only [hw',hh,he,h0,hC,mul_le_mul_of_nonneg_left hx0 h.C_pos.le,
      mul_le_mul_of_nonneg_left hxT h.C_pos.le]
  · exact hf i hi

end Bianchi32.TrueCurve
