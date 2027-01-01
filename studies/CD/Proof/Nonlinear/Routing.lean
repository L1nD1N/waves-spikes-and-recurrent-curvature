module
public import Bianchi51.Main
public import Bianchi32.Main

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter
open scoped Topology

open Bianchi51.Route
/-! Unfolding through a quadratic endpoint. We allow a degenerate
direction after the target leg. A forward-invariant set of forbidden
directions certifies regularity only where the itinerary needs it.
The crossing calculation adapts Bianchi51.Route, and the neighborhood
argument uses Bianchi32.ChamberPath. -/

variable {g : Basis2} {q p C t s : ℝ}

def NoTie (q p : ℝ) : Prop :=
  ∀ g : Basis2, g.Valid → ∀ i j : Wall, i ≠ j →
    ∀ t : ℝ, coord i (g.leg q p t) = 0 → coord j (g.leg q p t) ≠ 0

def Safe (p : ℝ) : Prop :=
  ∃ forbidden : W → Prop, ¬ forbidden (base.pt p) ∧
    (∀ v i, forbidden v → coord i v < 0 → forbidden (reflect i v)) ∧
    ∀ g : Basis2, g.Valid → ¬ forbidden (g.pt p) → Regular (unitDir (g.pt p))

private theorem first (hg : g.Valid) (hgen : NoTie q p) (ht : t < s)
    (hd : g.Depart q p t) (hn : ∃ i, coord i (g.leg q p s) < 0) :
    ∃ i, coord i (g.leg q p s) < 0 ∧ coord i (g.pt p) < 0 ∧
      t < g.time q p i ∧ g.time q p i < s ∧
      (∀ j, j ≠ i → 0 < coord j (g.leg q p (g.time q p i))) ∧
      (g.mirror i).Depart q p (g.time q p i) := by
  classical
  let S : Finset Wall := {Wall.frame1, Wall.frame3, Wall.curvature}
  let U := S.filter fun i => coord i (g.leg q p s) < 0
  have hU (i : Wall) : i ∈ U ↔ coord i (g.leg q p s) < 0 := by
    have hm : i ∈ S := by cases i <;> simp [S]
    simp [U,hm]
  have hu : U.Nonempty := by
    obtain ⟨i,hi⟩ := hn
    exact ⟨i,(hU i).mpr hi⟩
  obtain ⟨i,hui,hle⟩ := Finset.exists_min_image U (g.time q p) hu
  have hi := (hU i).mp hui
  obtain ⟨hneg,hst,hsq⟩ := crossing ht hd hi
  have he := g.leg_eq (q := q) hneg.ne
  have sep (j : Wall) (hne : j ≠ i) :
      0 < coord j (g.leg q p (g.time q p i)) := by
    by_contra! hj
    have hj' := hj.lt_of_ne (hgen g hg i j hne.symm _ he)
    obtain ⟨hnj,_,hji⟩ := crossing hst hd hj'
    apply hji.not_ge
    apply hle
    apply (hU j).mpr
    rw [leg_coord] at hj' ⊢
    linarith [mul_lt_mul_of_neg_right hsq hnj]
  refine ⟨i,hi,hneg,hst,hsq,sep,?_⟩
  intro j
  rw [leg_mirror,(mirrors i _ (g.pt q)).2.2.2 he]
  by_cases hj : j = i
  · subst j
    right
    rw [pt_mirror,(mirrors i _ (g.pt q)).2.1]
    exact ⟨he, neg_pos.mpr hneg⟩
  · exact Or.inl (sep j hj)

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

private theorem regular_near (hg : g.Valid) (hgen : Regular (unitDir (g.pt p))) :
    ∀ᶠ x in 𝓝 p, Regular (unitDir (g.pt x)) := by
  obtain ⟨_,_,hx,hc⟩ := hgen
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

/-- The terminal parameter is fixed, but the start of the first leg can
depend on the incident angle. Forward invariance is used backwards. -/
private theorem follow_near (F : Basis2 → ℕ)
    (hr : ∀ b : Basis2, b.Valid →
      ((∀ i : Wall, 0 ≤ coord i (b.leg q p s)) → ∀ x, b.pt x = base.pt x) ∧
      ∀ i : Wall, coord i (b.leg q p s) < 0 → F (b.mirror i) < F b)
    (hgen : NoTie q p) (hC : 0 < C) (ban : W → Prop)
    (ok : ¬ ban (base.pt p))
    (keep : ∀ v i, ban v → coord i v < 0 → ban (reflect i v))
    (reg : ∀ g : Basis2, g.Valid → ¬ ban (g.pt p) → Regular (unitDir (g.pt p)))
    {g : Basis2} {start : ℝ → ℝ} (hg : g.Valid)
    (hc : ContinuousAt start p) (ht : start p < s) (hd : g.Depart q p (start p)) :
    ¬ ban (g.pt p) ∧ ∀ᶠ x in 𝓝 p,
      GoodPath (mulW C (g.leg q x (start x))) (unitDir (g.pt x))
        (mulW C (base.leg q x s)) (unitDir (base.pt x)) := by
  by_cases hn : ∀ i, 0 ≤ coord i (g.leg q p s)
  · have he := (hr g hg).1 hn
    have hn' : ¬ ban (g.pt p) := by rwa [he p]
    refine ⟨hn',?_⟩
    filter_upwards [hc.eventually (gt_mem_nhds ht),regular_near hg (reg g hg hn')] with x hx hreg
    have hl : g.leg q x s = base.leg q x s := by rw [leg,leg,he q,he x]
    have hpos := mul_pos (mul_pos hC (sub_pos.mpr hx)) (g.height_pos hg x)
    have hf := GoodPath.free (Y := mulW C (g.leg q x (start x))) hreg hpos
    rw [Route.flight hg,hl,he x] at hf
    rw [he x]
    exact hf
  push Not at hn
  obtain ⟨i,hi,hneg,hts,hsq,hsep,hd'⟩ := first hg hgen ht hd hn
  let r : ℝ → ℝ := fun x => g.time q x i
  have hr' : ContinuousAt r p :=
    continuousAt_const.div (g.pt_cont i).continuousAt hneg.ne
  obtain ⟨hnb,hrec⟩ := follow_near F hr hgen hC ban ok keep reg (g.valid_mirror hg i) hr' hsq hd'
  have hn' : ¬ ban (g.pt p) := fun h =>
    hnb (by rw [pt_mirror]; exact keep _ _ h hneg)
  have hu : ∀ᶠ x in 𝓝 p, ∀ j, j ≠ i → 0 < coord j (g.leg q x (r x)) := by
    refine walls_eventually (fun j => ?_)
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ h => False.elim (h hj))
    have hjc : ContinuousAt (fun x => coord j (g.leg q x (r x))) p := by
      simp only [leg_coord]
      exact continuousAt_const.add (hr'.mul (g.pt_cont j).continuousAt)
    filter_upwards [hjc.eventually (lt_mem_nhds (hsep j hj))] with x hx _
    exact hx
  refine ⟨hn',?_⟩
  filter_upwards [hrec,hu,regular_near hg (reg g hg hn'),
    hc.tendsto.eventually_lt hr'.tendsto hts,(g.pt_cont i).continuousAt.eventually (gt_mem_nhds hneg)]
    with x hpath hsep' hreg ht' hn
  exact Route.step hg hC ht' hreg hn (g.leg_eq hn.ne) hsep' hpath
termination_by F g
decreasing_by exact (hr g hg).2 i hi

theorem corridor {start : ℝ → ℝ} (hg : g.Valid) (hc : ContinuousAt start p)
    (ht : start p < s) (hd : g.Depart q p (start p)) (hend : Inside (base.leg q p s))
    (hgen : NoTie q p) (hsafe : Safe p) (hC : 0 < C) :
    ∀ᶠ x in 𝓝 p,
      GoodPath (mulW C (g.leg q x (start x))) (unitDir (g.pt x))
        (mulW C (base.leg q x s)) (unitDir (base.pt x)) := by
  obtain ⟨F,hr⟩ := reduction (by norm_num [base,Valid] : base.Valid) hend
  obtain ⟨ban,ok,keep,reg⟩ := hsafe
  exact (follow_near F hr hgen hC ban ok keep reg hg hc ht hd).2

end Nonlinear.Gate
