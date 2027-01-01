module
public import Bianchi32.FreeCrossing

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Quantitative estimates for a section map compared to intersecting the
affine line with that same section. Norms are coordinatewise maxima. -/

variable {a : Face} {d e : Data} {L M B c s t D : ℝ}

def delay (w : Window d a c L M B) := w.time - a.ideal d c
def sectionErr (w : Window d a c L M B) (i : Wall) :=
  coord i (walls (orbit d.val w.time)) - coord i (prediction d (a.ideal d c))

namespace Window

variable (w : Window d a c L M B) (v : Window e a c L M B)
  (h0 : Close D (orbit d.val 0) (orbit e.val 0))

include w

theorem lower_ordered (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M) :
    t - s ≤ 2*B*(a.level d t - a.level d s) := by
  rcases hst.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope (a.level d) (a.speed d) h
    (a.level_cont d).continuousOn (fun u _ => a.level_deriv d u)
  rw [eq_div_iff (sub_pos.mpr h).ne'] at he
  rw [←he]
  have hb := w.speed_lower ⟨hs.trans hu.1.le,hu.2.le.trans ht⟩
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hst)]

theorem lower (hs : s ∈ Icc 0 M) (ht : t ∈ Icc 0 M) :
    |s-t| ≤ 2*B*|a.level d s - a.level d t| := by
  rcases le_total t s with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (w.lower_ordered ht.1 h hs.2).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg (by norm_num) w.inv_pos.le))
  · rw [abs_sub_comm,abs_sub_comm (a.level d s),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (w.lower_ordered hs.1 h ht.2).trans (mul_le_mul_of_nonneg_left (le_abs_self _)
      (mul_nonneg (by norm_num) w.inv_pos.le))

theorem sectionErr_eq (i : Wall) :
    sectionErr w i = posErr d w.time i + delay w * coord i (vel (orbit d.val 0)) := by
  simp only [sectionErr,posErr,delay,predict]
  ring

theorem section_error (i : Wall) : |sectionErr w i| ≤ 13*B*rapid L M := by
  have hp := rapid_pos L w.horizon
  have hb := w.inv_pos
  have h := (wall_error w.time_mem.1 w.free i).trans ((error_le L w.time_mem.1).trans
    (rapid_mono L w.time_mem.1 w.time_mem.2))
  rw [w.sectionErr_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hx := mul_le_mul w.time_error (vel_bound (sector d 0) i) (abs_nonneg _) (by positivity)
  unfold posErr delay
  linarith only [h,hx,mul_le_mul_of_nonneg_right w.inv hp.le]

theorem dir_error (i : Wall) : |dirErr d w.time i| ≤ rapid L M := by
  have hp := tiny_pos L
  have hv := vel_error w.time_mem.1 w.free i
  have hg := mul_le_mul_of_nonneg_left w.time_mem.2 (by positivity : 0 ≤ 48*tiny L)
  unfold dirErr
  linarith only [hp,hv,hg,speed_le L w.horizon]

include v h0

theorem time_lip : |w.time - v.time| ≤ 8*B*(1+M)*D := by
  have hc := together w.level w.horizon
    ((loss_le L w.horizon).trans (by linarith [w.error_small])) w.within v.within h0
  have hn : |a.level d v.time - a.level e v.time| ≤ 2*(2*(1+M)*D) :=
    a.normal_bound (hc _ v.time_mem).pos
  have hl := w.lower w.time_mem v.time_mem
  rw [w.hit.trans v.hit.symm,abs_sub_comm (a.level e v.time)] at hl
  exact hl.trans ((mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) w.inv_pos.le)).trans_eq
    (by ring))

theorem pair_error :
    ErrClose d e w.time v.time (9*rapid L M*B*(1+M)*D) := by
  have hp := rapid_pos L w.horizon
  have h := stability_stops w.level w.time_mem v.time_mem
    (by linarith [w.error_small]) w.free v.free h0
  have h1 : D ≤ B*(1+M)*D := by
    exact le_mul_of_one_le_left h0.nonneg (one_le_mul_of_one_le_of_one_le w.inv
      (by linarith [w.horizon]))
  refine h.mono ?_
  linarith only [mul_le_mul_of_nonneg_left h1 hp.le,
    mul_le_mul_of_nonneg_left (w.time_lip v h0) hp.le]

theorem delay_lip :
    |delay w - delay v| ≤ 22*rapid L M*B^2*(1+M)*D := by
  have hp := rapid_pos L w.horizon
  have hb := w.inv_pos
  have hd := h0.nonneg
  have hn := a.offset_pair (w.pair_error v h0)
  have he : (delay w-delay v)*a.slope d =
      -(a.offset d w.time-a.offset e v.time) + delay v*(a.slope e-a.slope d) := by
    unfold delay
    linarith only [w.offset_eq,v.offset_eq]
  have hf : |a.slope e - a.slope d| ≤ 2*D := a.normal_bound h0.symm.dir
  have hg : |delay v * (a.slope e-a.slope d)| ≤ 2*B*rapid L M*(2*D) := by
    rw [abs_mul]
    exact mul_le_mul v.time_error hf (abs_nonneg _) (by positivity)
  rw [show 22*rapid L M*B^2*(1+M)*D = B*(22*rapid L M*B*(1+M)*D) by ring]
  apply w.cancel
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [hn,hg,mul_nonneg (by positivity : 0 ≤ rapid L M*B*D) w.horizon]

/-- The section position residual has a Lipschitz bound uniform in both
the number of free flights elsewhere and the sign of the physical sheet. -/
theorem section_lip (i : Wall) :
    |sectionErr w i - sectionErr v i| ≤ 143*rapid L M*B^2*(1+M)*D := by
  have hp := rapid_pos L w.horizon
  have hb := w.inv_pos
  have hd := h0.nonneg
  have hm := w.horizon
  have h := (w.pair_error v h0).pos i
  have h' := product_error (h0.dir i) (w.delay_lip v h0)
    (vel_bound (sector d 0) i) v.time_error
  rw [w.sectionErr_eq,v.sectionErr_eq,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  rw [mul_comm (delay w),mul_comm (delay v)]
  have h1 := mul_le_mul_of_nonneg_right w.inv
    (by positivity : 0 ≤ rapid L M*B*(1+M)*D)
  have h2 := mul_nonneg (by positivity : 0 ≤ rapid L M*B*D) hm
  linarith only [h,h',h1,h2]

theorem dir_lip (i : Wall) :
    |dirErr d w.time i - dirErr e v.time i| ≤ 9*rapid L M*B*(1+M)*D :=
  (w.pair_error v h0).dir i

end Window
end Bianchi32.Free
