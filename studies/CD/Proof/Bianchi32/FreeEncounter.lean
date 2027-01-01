module
public import Bianchi32.FreeRobust

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! Locating the next actual contact. A previous outgoing wall may still
be exactly on the cut. In that case strict clearance starts just after time
zero, as follows from the sign of its physical derivative. -/

variable {p : Scale} {e d : Data} {s t : ℝ} {i : Wall}

structure Ready (p : Scale) (d : Data) : Prop where
  clear : Above p.L (walls (orbit d.val 0))
  away : ∀ i, coord i (walls (orbit d.val 0)) < p.A/2 →
    1 ≤ p.B*coord i (vel (orbit d.val 0))

theorem Ready.initial (hp : Above p.A (walls (orbit d.val 0))) : Ready p d := by
  constructor
  · intro j; linarith only [hp j,p.margin,p.duration,p.cut]
  · intro j hj; linarith only [hp j,hj,p.margin_pos]

theorem Ready.depart (h : Ready p d) (i : Wall) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), p.L < coord i (walls (orbit d.val u)) := by
  rcases (h.clear i).eq_or_lt with he|hl
  · have hh := h.away i (by linarith only [he,p.cut,p.duration,p.margin])
    have hf : Within d p.L 0 := by
      intro s hs
      rw [mem_Icc,le_antisymm_iff.symm] at hs
      exact hs ▸ h.clear
    have hu := (abs_le.mp (rate_close ⟨le_rfl,p.H_pos.le⟩ hf i)).1
    have hp : 0 < coord i (vel (orbit d.val 0)) + coord i (drift (orbit d.val 0)) := by
      apply pos_of_mul_pos_right _ p.inv_pos.le
      linarith only [hh,p.err_bound,mul_le_mul_of_nonneg_left hu p.inv_pos.le]
    have h' := right_decrease (Free.wall_deriv i d 0).neg (neg_lt_zero.mpr hp)
    filter_upwards [h'] with s hs
    simpa only [Pi.neg_apply,neg_lt_neg_iff,he] using hs
  · exact ((wall_cont i d).continuousAt.eventually (lt_mem_nhds hl)).filter_mono
      nhdsWithin_le_nhds

theorem Ready.depart_low (h : Ready p d) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), p.L < low (walls (orbit d.val u)) := by
  filter_upwards [h.depart .frame1,h.depart .frame3,h.depart .curvature] with u hu hv hw
  exact lt_min hu (lt_min hv hw)

theorem seek_low {g : ℝ → ℝ} {L : ℝ} (hc : Continuous g) (ht : 0 < t)
    (h0 : L ≤ g 0) (hg : ∀ᶠ u in 𝓝[>] (0:ℝ), L < g u) (hh : g t ≤ L) :
    ∃ s ∈ Ioc 0 t, g s = L ∧ ∀ u ∈ Icc 0 s, L ≤ g u := by
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
  obtain ⟨r,hr,hbr⟩ := exists_between (lt_min hb ht)
  obtain ⟨hb1,ht1⟩ := lt_min_iff.mp hbr
  have hc' : Continuous (fun s => g (r+s)-L) :=
    (hc.comp (continuous_const.add continuous_id')).sub continuous_const
  have h1 : 0 < g (r+0)-L := by rw [add_zero]; exact sub_pos.mpr (hb' ⟨hr,hb1⟩)
  have h2 : g (r+(t-r))-L ≤ 0 := by rw [add_sub_cancel]; exact sub_nonpos.mpr hh
  obtain ⟨w,hw,hwt,hw0,hw'⟩ := first_zero hc' h1 (sub_nonneg.mpr ht1.le) h2
  refine ⟨r+w,⟨by linarith,by linarith⟩,sub_eq_zero.mp hw0,?_⟩
  intro u hu
  rcases hu.1.eq_or_lt with hz|hz
  · subst u; exact h0
  rcases hu.2.eq_or_lt with he|he
  · subst u; exact (sub_eq_zero.mp hw0).ge
  rcases le_or_gt r u with h|h
  · have hx := hw' (u-r) ⟨sub_nonneg.mpr h,by linarith⟩
    rw [add_sub_cancel] at hx
    exact (sub_pos.mp hx).le
  · exact (show L < g u from hb' ⟨hz,h.trans hb1⟩).le

theorem low_coord (Y : W) : ∃ i, coord i Y = low Y := by
  rcases min_choice Y.m (min Y.u Y.v) with h|h
  · exact ⟨.frame1,h.symm⟩
  rcases min_choice Y.u Y.v with e|e
  · exact ⟨.frame3,(h.trans e).symm⟩
  · exact ⟨.curvature,(h.trans e).symm⟩

theorem Ready.alternative (h : Ready p d) :
    Within d p.L t ∨ ∃ s ∈ Ioc 0 t, Within d p.L s ∧
      ∃ i, coord i (walls (orbit d.val s)) = p.L := by
  by_cases hf : Within d p.L t
  · exact Or.inl hf
  right
  unfold Within at hf
  push Not at hf
  obtain ⟨u,hu,hn⟩ := hf
  have hu0 : 0 < u := hu.1.lt_of_ne (by intro he; subst u; exact hn h.clear)
  obtain ⟨s,hs,he,hf⟩ := seek_low (low_cont d) hu0 (low_le.mpr h.clear) h.depart_low
    (le_of_not_ge (fun hh => hn (low_le.mp hh)))
  obtain ⟨i,hi⟩ := low_coord (walls (orbit d.val s))
  exact ⟨s,⟨hs.1,hs.2.trans hu.2⟩,fun _ h => low_le.mp (hf _ h),i,hi.trans he⟩

end Bianchi32.Free
