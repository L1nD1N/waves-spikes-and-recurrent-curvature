module
public import Bianchi32.FreeEncounter

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! Signs and margins at a contact. A nonpositive secant speed forces
a small upper bound on the initial velocity. The angular exclusion at
the endpoint then makes its normal velocity strictly negative. -/

variable {p : Scale} {e d : Data} {s t : ℝ} {i : Wall}

theorem secant_speed (hs : s ∈ Ioc 0 p.H) (hf : Within d p.L s)
    (hi : coord i (walls (orbit d.val s)) = p.L) :
    coord i (vel (orbit d.val 0)) ≤ p.err := by
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope
    (fun s => coord i (walls (orbit d.val s)))
    (fun s => coord i (vel (orbit d.val s))+coord i (drift (orbit d.val s)))
    hs.1 (wall_cont i d).continuousOn (fun s _ => Free.wall_deriv i d s)
  have hn : coord i (vel (orbit d.val u))+coord i (drift (orbit d.val u)) ≤ 0 := by
    rw [he,hi,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf 0 ⟨le_rfl,hs.1.le⟩ i)) hs.1.le
  have hh := (abs_le.mp (rate_close ⟨hu.1.le,hu.2.le.trans hs.2⟩ (hf.mono hu.2.le) i)).1
  linarith only [hn,hh]

theorem entry_length (h : Ready p d) (hs : s ∈ Ioc 0 p.H) (hf : Within d p.L s)
    (hi : coord i (walls (orbit d.val s)) = p.L) :
    p.A ≤ 48*s := by
  have hh := mul_le_mul_of_nonneg_left (secant_speed hs hf hi) p.inv_pos.le
  have hd : p.A/2 ≤ coord i (walls (orbit d.val 0)) := by
    by_contra! h'
    linarith only [hh,h.away i h',p.err_bound]
  have hw := (abs_le.mp (wall_change d i s)).1
  rw [abs_of_pos hs.1] at hw
  linarith only [hw,hi,hd,p.margin,p.duration,p.cut]

theorem entry_velocity (hs : s ∈ Ioc 0 p.H) (hf : Within d p.L s)
    (hi : coord i (walls (orbit d.val s)) = p.L) (ht : Contact p (orbit d.val s) i) :
    coord i (vel (orbit d.val s)) ≤ -p.a ∧
    2 ≤ p.B*Face.slope (.incoming i) d := by
  have hov := secant_speed hs hf hi
  have hh := abs_le.mp (dir_close ⟨hs.1.le,hs.2⟩ hf i)
  have hs' : coord i (vel (orbit d.val s)) ≤ -p.a := by
    rcases le_or_gt 0 (coord i (vel (orbit d.val s))) with h|h
    · have h' := ht.speed
      rw [abs_of_nonneg h] at h'
      have hbad : p.a ≤ 2*p.err := by linarith only [hh,hov,h']
      linarith only [p.transverse,p.err_bound,mul_le_mul_of_nonneg_left hbad p.inv_pos.le]
    · have h' := ht.speed
      rw [abs_of_neg h] at h'
      linarith
  refine ⟨hs',?_⟩
  have he : coord i (vel (orbit d.val 0)) ≤ -p.a + p.err := by linarith only [hh,hs']
  simp only [Face.slope,Face.normal]
  linarith only [mul_le_mul_of_nonneg_left he p.inv_pos.le,p.transverse,p.err_bound]

theorem incoming_gap (h : Ready p d) (hs : s ∈ Ioc 0 p.H) (hf : Within d p.L s)
    (hi : coord i (walls (orbit d.val s)) = p.L) (ht : Contact p (orbit d.val s) i) :
    Gap p d (.incoming i) (-p.L) s ∧ Entry p (advance d s) i := by
  obtain ⟨hu,hv⟩ := entry_velocity hs hf hi ht
  have he : EndFace p d (.incoming i) (-p.L) s := by
    refine ⟨entry_length h hs hf hi,hs.2,hf,congrArg Neg.neg hi,hv,?_⟩
    exact fun j hj => ht.far j (fun e => hj (congrArg Face.incoming e.symm))
  refine ⟨he.gap,?_⟩
  constructor <;> simp only [run_advance,add_zero]
  · exact hi
  · exact ht.far
  · exact hu
  · exact ht.first
  · exact ht.regular

theorem final_gap (ht : p.A ≤ 48*t) (hh : t ≤ p.H) (hf : Within d p.L t)
    (he : Above p.A (walls (orbit d.val t))) :
    Gap p d .horizontal (height (walls (orbit d.val t))) t := by
  have hv : 2 ≤ p.B*Face.slope .horizontal d := by
    rw [Face.horizontal_slope]; linarith [p.inverse]
  exact EndFace.gap ⟨ht,hh,hf,rfl,hv,fun j _ => he j⟩

end Bianchi32.Free
