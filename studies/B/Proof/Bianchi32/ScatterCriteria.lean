module
public import Bianchi32.ScatterExit

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Flight.TrueFrame
open BianchiPast (Sector)
open scoped Topology

/-! Initial criteria in the original velocity coordinates. The only
extra margin at the curvature wall excludes the outgoing zero of x. -/

variable {q : State} {i : Wall} {d : Data} {L H M B : ℝ}

theorem scale_of_separation (hl : 0 ≤ L) (hb : 1 ≤ B)
    (ht : B * (2*L + 100*B) ≤ M) (hs : 100*B^2*tiny L ≤ 1) (hh : L+100*M ≤ H) :
    Scale L H M B := by
  refine ⟨hl,hb,ht,hs,?_⟩
  have hp := zero_lt_one.trans_le hb
  have hm : 100*B ≤ M := by
    linarith only [ht,mul_nonneg hp.le hl,mul_le_mul_of_nonneg_right hb hp.le]
  have hm' : 0 < 1+M := by linarith
  unfold reserve tiny
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp,Real.log_exp,Real.log_exp]
  norm_num
  linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 10),Real.log_le_self hp.le,
    Real.log_le_self hm'.le,hm,hb,hh]

theorem original_incidence (h : Sector q) (_hb : 1 ≤ B)
    (hi : 24 ≤ -B*coord i (vel q)) : 4 ≤ -B*f i q := by
  cases i with
  | frame1 | frame3 => exact le_trans (by norm_num) hi
  | curvature =>
    rw [curvature_velocity h,←mul_div_assoc,le_div_iff₀ (width_pos h)]
    simp only [coord,vel,ray] at hi
    linarith only [hi,(widths h).2]

theorem original_margin (s : Scale L H M B) (h : Sector q)
    (hc : coord .curvature (walls q) = L)
    (hi : 24 ≤ -B*coord .curvature (vel q)) (hx : 100 ≤ B*|q 0+8/5|) :
    16 ≤ B*|g .curvature q-1/4| := by
  have hp := s.pos
  have hw := width_pos h
  have hf := original_incidence h s.inverse hi
  have hf' : f .curvature q < 0 :=
    neg_of_mul_pos_right (lt_of_lt_of_le (by norm_num) hf) (neg_nonpos.mpr hp.le)
  have he : f .curvature q+1/2 = (5/2)*(q 0+8/5)/width q := by
    rw [curvature_velocity h]
    field_simp
    unfold width
    ring
  have h1 : 40 ≤ B*|f .curvature q+1/2| := by
    rw [he,abs_div,abs_of_pos hw,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5/2),
      ←mul_div_assoc,le_div_iff₀ hw]
    linarith only [hx,(widths h).2]
  have h2 : 20 ≤ B*|f .curvature q^2-1/4| := by
    rw [show f .curvature q^2-1/4 = (f .curvature q+1/2)*(f .curvature q-1/2) by ring,
      abs_mul,abs_of_neg (by linarith : f .curvature q-1/2 < 0)]
    linarith only [h1,mul_nonpos_of_nonneg_of_nonpos ((by norm_num : (0:ℝ) ≤ 40).trans h1) hf'.le]
  have hn : B*N .curvature q ≤ 1 := by
    rw [potential .curvature h,hc]
    have h3 := mul_le_mul_of_nonneg_right (factor_bounds .curvature h).2 (tiny_pos L).le
    have h4 := mul_le_mul_of_nonneg_right s.inverse (mul_nonneg hp.le (tiny_pos L).le)
    linarith only [s.small,h4,mul_le_mul_of_nonneg_left h3 hp.le]
  have h3 := abs_sub_le (f .curvature q^2) (g .curvature q) (1/4)
  rw [abs_sub_comm (f .curvature q^2) (g .curvature q),g,add_sub_cancel_left,
    abs_of_nonneg (N_bounds .curvature h).1] at h3
  unfold g
  linarith only [h2,hn,mul_le_mul_of_nonneg_left h3 hp.le]

theorem window (s : Scale L H M B) (hc : coord i (walls (pt d 0)) = L)
    (hf : Far i (H + 12*M) (pt d 0))
    (hi : 24 ≤ -B*coord i (vel (pt d 0)))
    (hx : i = .curvature → 100 ≤ B*|pt d 0 0+8/5|) : Window d i L H M B := by
  refine ⟨s,hc,hf,original_incidence (sector d 0) s.inverse hi,?_⟩
  intro hi'
  subst i
  exact original_margin s (sector d 0) hc hi (hx rfl)

/-- A time M common to a whole family. Every point on the resulting
family is already on an outgoing free leg. -/
theorem observation (w : Window d i L H M B) :
    L ≤ coord i (walls (pt d M)) ∧ 1 ≤ B * coord i (vel (pt d M)) ∧
    Far i H (pt d M) ∧ ∀ j, |coord j (walls (pt d M))-coord j (walls (pt d 0))| ≤ 12*M := by
  refine ⟨w.clear,w.outgoing,w.distant_at w.stop,fun j => ?_⟩
  simpa only [abs_of_nonneg w.toScale.horizon] using Flight.wall_change d j M

end Bianchi32.Scatter
