module
public import Bianchi32.FreeField

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Quantitative free-flight comparison for the exact flow. Only the two
endpoints of the predicted affine segment have to clear the safety level. -/

variable {d : Data} {L t s : ℝ} {Y P : W}

def Within (d : Data) (L t : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, Above L (walls (orbit d.val s))

def prediction (d : Data) (t : ℝ) : W :=
  joint (walls (orbit d.val 0)) (vel (orbit d.val 0)) t

def error (L t : ℝ) : ℝ := 50 * tiny L * (1+t)^2

theorem coord_joint (i : Wall) (Y P : W) (t : ℝ) :
    coord i (joint Y P t) = coord i Y + t * coord i P := by cases i <;> rfl

theorem predict (d : Data) (t : ℝ) (i : Wall) :
    coord i (prediction d t) =
      coord i (walls (orbit d.val 0)) + t * coord i (vel (orbit d.val 0)) :=
  coord_joint i _ _ _

theorem error_mono (L : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) :
    error L s ≤ error L t := by
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · have := tiny_pos L; positivity

theorem Within.mono (h : Within d L t) (hst : s ≤ t) : Within d L s :=
  fun _ hu => h _ ⟨hu.1,hu.2.trans hst⟩

theorem above_joint (h0 : Above L Y) (ht : Above L (joint Y P t)) (hs : s ∈ Icc 0 t) :
    Above L (joint Y P s) := by
  intro i
  rw [coord_joint]
  rcases le_total 0 (coord i P) with h|h
  · exact (h0 i).trans (le_add_of_nonneg_right (mul_nonneg hs.1 h))
  · have hu := ht i
    rw [coord_joint] at hu
    exact hu.trans (add_le_add_right (mul_le_mul_of_nonpos_right hs.2 h) _)

theorem scalar_error {f f' : ℝ → ℝ} {c : ℝ} (hd : ∀ s, HasDerivAt f (f' s) s)
    (ht : 0 ≤ t) (hb : ∀ s ∈ Icc 0 t, |f' s| ≤ c) :
    |f t - f 0| ≤ c * t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope f f' h hc.continuousOn (fun s _ => hd s)
  rw [sub_zero,eq_div_iff h.ne'] at he
  rw [←he,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (hb s ⟨hs.1.le,hs.2.le⟩) ht

theorem vel_error (ht : 0 ≤ t) (hf : Within d L t) (i : Wall) :
    |coord i (vel (orbit d.val t)) - coord i (vel (orbit d.val 0))| ≤ 48*tiny L*t :=
  scalar_error (vel_deriv i d) ht (fun s hs => accel_bound (sector d s) (hf s hs) i)

theorem speed_error (ht : 0 ≤ t) (hf : Within d L t) (i : Wall) :
    |coord i (vel (orbit d.val t)) + coord i (drift (orbit d.val t))
      - coord i (vel (orbit d.val 0))| ≤ 48*tiny L*t + 2*tiny L := by
  have hv := abs_le.mp (vel_error ht hf i)
  have he := abs_le.mp (drift_bound (sector d t) (hf t ⟨ht,le_rfl⟩) i)
  rw [abs_le]
  constructor <;> linarith

theorem wall_error (ht : 0 ≤ t) (hf : Within d L t) (i : Wall) :
    |coord i (walls (orbit d.val t)) - coord i (prediction d t)| ≤ error L t := by
  have hp := tiny_pos L
  let v := coord i (vel (orbit d.val 0))
  have hd := fun s => (wall_deriv i d s).sub ((hasDerivAt_id' s).mul_const v)
  have hu := scalar_error hd ht (c := 48*tiny L*t + 2*tiny L) (by
    intro s hs
    simp only [one_mul]
    exact (speed_error hs.1 (hf.mono hs.2) i).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hs.2 (by positivity)) _))
  simp only [Pi.sub_apply, zero_mul, sub_zero, v] at hu
  rw [predict,show coord i (walls (orbit d.val t)) -
      (coord i (walls (orbit d.val 0)) + t * coord i (vel (orbit d.val 0))) =
      coord i (walls (orbit d.val t)) - t * coord i (vel (orbit d.val 0)) -
      coord i (walls (orbit d.val 0)) by ring]
  refine hu.trans ?_
  unfold error
  nlinarith only [hp,mul_nonneg hp.le ht,mul_nonneg hp.le (sq_nonneg t)]

def low (Y : W) : ℝ := min Y.m (min Y.u Y.v)

theorem low_lt : L < low Y ↔ ∀ i : Wall, L < coord i Y := by
  simp only [low,lt_min_iff]
  constructor
  · intro H i
    cases i
    · exact H.1
    · exact H.2.1
    · exact H.2.2
  · intro H
    exact ⟨H .frame1,H .frame3,H .curvature⟩

theorem low_le : L ≤ low Y ↔ Above L Y := by
  simp only [low,le_min_iff]
  constructor
  · intro H i
    cases i
    · exact H.1
    · exact H.2.1
    · exact H.2.2
  · intro H
    exact ⟨H .frame1,H .frame3,H .curvature⟩

theorem wall_cont (i : Wall) (d : Data) :
    Continuous (fun t => coord i (walls (orbit d.val t))) :=
  continuous_iff_continuousAt.mpr fun t => (wall_deriv i d t).continuousAt

theorem low_cont (d : Data) : Continuous (fun t => low (walls (orbit d.val t))) :=
  (wall_cont .frame1 d).min ((wall_cont .frame3 d).min (wall_cont .curvature d))

/-- The first exit from the region of small forces would require a wall
error at least one, in contradiction with the estimate up to that exit. -/
theorem clear_segment (he : error L t < 1)
    (h0 : Above (L+1) (walls (orbit d.val 0))) (h1 : Above (L+1) (prediction d t)) :
    Within d L t := by
  intro u hu
  by_contra hn
  have hp := sub_pos.mpr (lt_of_lt_of_le (lt_add_one L) (low_le.mpr h0))
  have hm := sub_nonpos.mpr (le_of_not_ge (fun h => hn (low_le.mp h)))
  obtain ⟨s,hs,hsu,hs0,hs'⟩ := first_zero
    ((low_cont d).sub continuous_const) hp hu.1 hm
  have hst := hsu.trans hu.2
  have hf : Within d L s := by
    intro w hw
    apply low_le.mp
    rcases hw.2.eq_or_lt with h|h
    · subst w; exact (sub_eq_zero.mp hs0).ge
    · exact (sub_pos.mp (hs' w ⟨hw.1,h⟩)).le
  have hl : L < low (walls (orbit d.val s)) := by
    apply low_lt.mpr
    intro i
    have hu := (abs_lt.mp ((wall_error hs.le hf i).trans_lt
      ((error_mono L hs.le hst).trans_lt he))).1
    have hb : Above (L+1) (prediction d s) := above_joint h0 h1 ⟨hs.le,hst⟩
    linarith only [hu,hb i]
  exact (sub_pos.mpr hl).ne' hs0

end Bianchi32.Free
