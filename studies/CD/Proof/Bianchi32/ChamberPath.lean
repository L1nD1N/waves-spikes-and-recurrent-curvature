module
public import Bianchi32.ChamberHits

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology

theorem walls_eventually {α : Type*} {f : Filter α} {P : α → Wall → Prop}
    (h : ∀ i, ∀ᶠ x in f, P x i) : ∀ᶠ x in f, ∀ i, P x i := by
  filter_upwards [h .frame1,h .frame3,h .curvature] with x h₁ h₂ h₃ i
  cases i <;> assumption

private theorem unitDir_regular {x y : ℝ} (hh : 0 < height (spin x y))
    (hx : X (spin x y) ≠ 0) (hc : ∀ i, coord i (spin x y) ≠ 0) :
    Regular (unitDir (spin x y)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [unitDir,height_mul,inv_mul_cancel₀ hh.ne']
  · have he (t : ℝ) (P : W) : gram (mulW t P) (mulW t P) = t^2 * gram P P := by
      rw [chamber_square,chamber_square]
      unfold mulW
      ring
    rw [unitDir,he,spin_gram,mul_zero]
  · have he (t : ℝ) (P : W) : X (mulW t P) = t * X P := by
      unfold X mulW
      ring
    rw [unitDir,he]
    exact mul_ne_zero (inv_ne_zero hh.ne') hx
  · intro i
    rw [unitDir,coord_mul]
    exact mul_ne_zero (inv_ne_zero hh.ne') (hc i)

private theorem before_near {q : ℝ} (hq : q < -2) (hp' : rangeOK (focus q)) :
    ContinuousAt (fun z : ℝ × ℝ => before q z.1 z.2) (focus q,0) ∧
    before q (focus q) 0 = q^2 := by
  have hn : q ≠ 0 := by linarith
  have h₁ : 1 - (focus q)^2 ≠ 0 := by linarith [(incidence _ hp').1]
  have h₂ : focus q ≠ 0 := by linarith [hp'.1]
  constructor
  · unfold before hitM hitV
    exact ((continuousAt_const.div (continuousAt_const.sub
      (continuousAt_fst.pow 2)) h₁).min
      (continuousAt_const.div continuousAt_fst h₂)).sub continuousAt_snd
  · have hm : hitM q (focus q) = q^2 := by
      apply (div_eq_iff h₁).mpr
      unfold focus
      field_simp
    have hv : hitV q (focus q) = q^2 := by
      apply (div_eq_iff h₂).mpr
      unfold focus
      field_simp
    rw [before,hm,hv,min_self,sub_zero]

namespace Basis2
variable {g : Basis2} {q p C t s : ℝ}

theorem pt_cont (g : Basis2) (i : Wall) : Continuous (fun x => coord i (g.pt x)) := by
  cases i <;> simp only [pt,spin,num,den,coord] <;> fun_prop

theorem height_cont (g : Basis2) : Continuous (fun x => height (g.pt x)) := by
  simp only [pt,spin_height,num,den]
  fun_prop

private theorem regular_near (hg : g.Valid) (hgen : Nonquad p) :
    ∀ᶠ x in 𝓝 p, Regular (unitDir (g.pt x)) := by
  obtain ⟨_,_,hx,hc⟩ := hgen.regular hg
  have hx' : X (g.pt p) ≠ 0 := by
    intro h
    apply hx
    unfold X at h
    unfold unitDir X mulW
    simp only
    linear_combination (height (g.pt p))⁻¹ * h
  have hc' (i : Wall) : coord i (g.pt p) ≠ 0 := by
    intro h
    apply hc i
    rw [unitDir,coord_mul,h,mul_zero]
  have hu : Continuous (fun x => X (g.pt x)) := by
    simp only [X,pt,spin,num,den]
    fun_prop
  have hne : ∀ᶠ x in 𝓝 p, ∀ i, coord i (g.pt x) ≠ 0 :=
    walls_eventually fun i => (g.pt_cont i).continuousAt.eventually_ne (hc' i)
  filter_upwards [hu.continuousAt.eventually_ne hx',hne] with x h₁ h₂
  exact unitDir_regular (g.height_pos hg x) h₁ h₂

private theorem flight (hg : g.Valid) (q p C t s : ℝ) :
    joint (mulW C (g.leg q p t)) (unitDir (g.pt p))
      (C*(s-t)*height (g.pt p)) = mulW C (g.leg q p s) := by
  have hh := g.height_pos hg p
  simp only [unitDir,leg,mulW,joint,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

private theorem reflect_dir (hg : g.Valid) (p : ℝ) (i : Wall) :
    unitDir (reflect i (unitDir (g.pt p))) = unitDir ((g.mirror i).pt p) := by
  rw [pt_mirror,unitDir.eq_def (g.pt p),reflect_mul,unitDir_mul (inv_ne_zero (g.height_pos hg p).ne')]

private theorem path_step (hg : g.Valid) (hC : 0 < C) (ht : t < s)
    (hr : Regular (unitDir (g.pt p))) {i : Wall} (hi : coord i (g.pt p) < 0)
    (he : coord i (g.leg q p s) = 0)
    (hsep : ∀ j, j ≠ i → 0 < coord j (g.leg q p s)) {Z D : W}
    (hpath : GoodPath (mulW C ((g.mirror i).leg q p s))
      (unitDir ((g.mirror i).pt p)) Z D) :
    GoodPath (mulW C (g.leg q p t)) (unitDir (g.pt p)) Z D := by
  have hh := g.height_pos hg p
  refine GoodPath.hit (t := C*(s-t)*height (g.pt p)) (i := i)
    hr (by have := sub_pos.mpr ht; positivity) ?_ ?_ ?_ ?_
  · rw [unitDir,coord_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hh) hi
  · rw [flight hg,coord_mul,he,mul_zero]
  · intro j hj
    rw [flight hg,coord_mul]
    exact mul_pos hC (hsep j hj)
  · rw [flight hg,reflect_dir hg]
    rw [leg_mirror,(mirrors i _ (g.pt p)).2.2.2 he] at hpath
    exact hpath


private theorem last_chamber (hg : g.Valid) (hn : ∀ i, 0 ≤ g.tip i)
    (hq : q < -2) (ht0 : 0 ≤ t) (ht : t < q^2)
    (hs : g.Depart q (focus q) t) :
    ∀ x, g.pt x = hp x 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := g.reduced hg hn
  have hh (i : Wall) (hi : g.tip i = 0) : 0 < coord i (g.pt q) := by
    have hu := g.through_tip i (show q ≠ 0 by linarith)
    rw [coord_joint,hi,Int.cast_zero,mul_zero] at hu
    have hd := hs i
    rw [leg_coord] at hd
    have hl : coord i (g.pt (focus q)) < 0 := by
      by_contra! h
      rcases hd with h'|⟨h',h''⟩
      · linarith [mul_le_mul_of_nonneg_right ht.le h]
      · linarith [mul_lt_mul_of_pos_right ht h'']
    linarith [mul_neg_of_pos_of_neg (ht0.trans_lt ht) hl]
  exact g.reduced_pt hg hn hq (hh .frame1 (by simp [tip,h₁,h₂]))
    (hh .curvature (by simp [tip,h₃]))

private theorem finish (hg : g.Valid) (hgen : Nonquad q)
    (hq : q < -2) (hp' : focus q ∈ Ioo (39/100:ℝ) (41/100))
    (hC : 0 < C) {s : ℝ → ℝ} (hc : ContinuousAt s (focus q))
    (ht : s (focus q) < q^2) (hpt : ∀ x, g.pt x = hp x 0) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (focus q,0), 0 < z.2 →
      Inside (mulW C (Aim.pos q z.1 z.2)) ∧
      GoodPath (mulW C (g.leg q z.1 (s z.1))) (unitDir (g.pt z.1))
        (mulW C (Aim.pos q z.1 z.2)) (unitDir (hp z.1 0)) := by
  obtain ⟨hb,he⟩ := before_near hq ⟨hp'.1.le,hp'.2.le⟩
  have hfst : Tendsto Prod.fst (𝓝 (focus q,(0:ℝ))) (𝓝 (focus q)) := continuousAt_fst
  have htime : ∀ᶠ z : ℝ × ℝ in 𝓝 (focus q,0), s z.1 < before q z.1 z.2 :=
    (hc.tendsto.comp hfst).eventually_lt hb.tendsto (by dsimp; rwa [he])
  have hu : ∀ᶠ z : ℝ × ℝ in 𝓝 (focus q,0), 0 < (Aim.pos q z.1 z.2).u := by
    have hcont : ContinuousAt (fun z : ℝ × ℝ => (Aim.pos q z.1 z.2).u) (focus q,0) := by
      exact continuousAt_const.add (hb.mul (continuousAt_const.add
        (continuousAt_const.mul continuousAt_fst)))
    apply hcont.eventually (lt_mem_nhds _)
    change 0 < (joint _ _ (before q (focus q) 0)).u
    rw [he,vertex q hq]
    simp only
    positivity
  filter_upwards [hfst.eventually (Ioo_mem_nhds hp'.1 hp'.2),
    hfst.eventually (regular_near hg hgen.focus),htime,hu] with z hz hr ht' hu' hd
  have hz' : rangeOK z.1 := ⟨hz.1.le,hz.2.le⟩
  obtain ⟨hm,hv⟩ := margins q z.1 z.2 hz' hd
  constructor
  · intro i
    rw [coord_mul]
    apply mul_pos hC
    cases i <;> simp only [coord] <;> linarith
  · have hh := g.height_pos hg z.1
    have hpos := mul_pos (mul_pos hC (sub_pos.mpr ht')) hh
    have hf := GoodPath.free (Y := mulW C (g.leg q z.1 (s z.1))) hr hpos
    rw [flight hg] at hf
    have he' : g.leg q z.1 (before q z.1 z.2) = Aim.pos q z.1 z.2 := by
      rw [leg,hpt,hpt,Aim.pos]
    rw [he',hpt z.1] at hf
    rw [hpt z.1]
    exact hf


/-- Simultaneous stability in the angle and in the final positive
shortening parameter. Each recursive step is one ordinary mirror. -/
theorem finite_path {g : Basis2} (hg : g.Valid) (hgen : Nonquad q)
    (hq : q < -2) (hp' : focus q ∈ Ioo (39/100:ℝ) (41/100))
    (hC : 0 < C) {s : ℝ → ℝ} (hc : ContinuousAt s (focus q))
    (ht0 : 0 ≤ s (focus q)) (ht : s (focus q) < q^2)
    (hs : g.Depart q (focus q) (s (focus q))) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (focus q,0), 0 < z.2 →
      Inside (mulW C (Aim.pos q z.1 z.2)) ∧
      GoodPath (mulW C (g.leg q z.1 (s z.1))) (unitDir (g.pt z.1))
        (mulW C (Aim.pos q z.1 z.2)) (unitDir (hp z.1 0)) := by
  by_cases hn : ∀ i, 0 ≤ g.tip i
  · exact finish hg hgen hq hp' hC hc ht (last_chamber hg hn hq ht0 ht hs)
  push Not at hn
  obtain ⟨i,hi,hneg,hts,hsq,hsep,hd⟩ := first_hit hg hgen hq ht hs hn
  let r : ℝ → ℝ := fun x => g.time q x i
  have hr : ContinuousAt r (focus q) :=
    continuousAt_const.div (g.pt_cont i).continuousAt hneg.ne
  have hrec := finite_path (g.valid_mirror hg i) hgen hq hp' hC hr
    (ht0.trans hts.le) hsq hd
  have hfst : Tendsto Prod.fst (𝓝 (focus q,(0:ℝ))) (𝓝 (focus q)) := continuousAt_fst
  have hu : ∀ᶠ x in 𝓝 (focus q), ∀ j, j ≠ i → 0 < coord j (g.leg q x (r x)) := by
    refine walls_eventually (fun j => ?_)
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ h => False.elim (h hj))
    have hjc : ContinuousAt (fun x => coord j (g.leg q x (r x))) (focus q) := by
      simp only [leg_coord]
      exact continuousAt_const.add (hr.mul (g.pt_cont j).continuousAt)
    filter_upwards [hjc.eventually (lt_mem_nhds (hsep j hj))] with x hx _
    exact hx
  filter_upwards [hrec,hfst.eventually hu,hfst.eventually (regular_near hg hgen.focus),
    hfst.eventually (hc.tendsto.eventually_lt hr.tendsto hts),
    hfst.eventually ((g.pt_cont i).continuousAt.eventually (gt_mem_nhds hneg))]
    with z hpath hsep' hr' ht' hn' hz
  obtain ⟨hin,hpath'⟩ := hpath hz
  exact ⟨hin,path_step hg hC ht' hr' hn' (g.leg_eq hn'.ne) hsep' hpath'⟩
termination_by g.weight.toNat
decreasing_by exact g.descent i hi

end Basis2
end Bianchi32.Chamber
