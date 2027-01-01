module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Bianchi32.Transport
open BianchiZero Set Filter
open scoped Topology

/-! Density of simple wall hits. We first keep the forward angle fixed and
vary the backward endpoint of the null line. Rational backward parameters
are dense in every angular chart. Finally we use compactness on the exact
wall to pass from nonquadratic forward directions to every incoming ray. -/

namespace Target

private theorem interior_start (i : Wall) (P : W) (hin : coord i P < 0) :
    ∃ Y, Inside Y ∧ SimpleHit i Y P := by
  classical
  let y (j : Wall) := if j = i then -coord j P else |coord j P| + 1
  let Y : W := ⟨y .frame1, y .frame3, y .curvature⟩
  have he (j : Wall) : coord j Y = y j := by cases j <;> rfl
  refine ⟨Y, ?_, hin, 1, zero_lt_one, ?_, ?_⟩
  · intro j
    rw [he]
    by_cases hj : j = i
    · simpa [y,hj] using hin
    · simp only [y, ite_eq_right hj]
      positivity
  · rw [coord_joint, he]
    simp [y]
  · intro j hj
    rw [coord_joint, he]
    simp only [y, ite_eq_right hj, one_mul]
    linarith only [neg_le_abs (coord j P)]

/-- Interior and transverse contact persist for any continuous family of
initial coordinates and directions. The hit time is the ratio of the two
normal coordinates with the sign reversed. -/
theorem stable_hit {α : Type*} [TopologicalSpace α] {x : α} {i : Wall}
    (Y P : α → W) (cy : ∀ j, ContinuousAt (fun u => coord j (Y u)) x)
    (cp : ∀ j, ContinuousAt (fun u => coord j (P u)) x)
    (hy : Inside (Y x)) (hs : SimpleHit i (Y x) (P x)) :
    ∀ᶠ u in 𝓝 x, Inside (Y u) ∧ SimpleHit i (Y u) (P u) := by
  obtain ⟨hi,t,_,hz,hsep⟩ := hs
  let T (u : α) := -coord i (Y u) / coord i (P u)
  have htc : ContinuousAt T x := (cy i).neg.div (cp i) hi.ne
  have htq : T x = t := by
    rw [coord_joint] at hz
    exact (div_eq_iff hi.ne).mpr (by linarith)
  have h1 : ∀ᶠ u in 𝓝 x, Inside (Y u) := by
    apply walls_eventually
    intro j
    exact (cy j).eventually (lt_mem_nhds (hy j))
  have h2 : ∀ᶠ u in 𝓝 x, ∀ j, j ≠ i → 0 < coord j (joint (Y u) (P u) (T u)) := by
    apply walls_eventually
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall (fun _ hn => (hn hj).elim)
    have hcont : ContinuousAt (fun u => coord j (joint (Y u) (P u) (T u))) x := by
      simp only [coord_joint]
      exact (cy j).add (htc.mul (cp j))
    have hpos : 0 < coord j (joint (Y x) (P x) (T x)) := htq.symm ▸ hsep j hj
    exact (hcont.eventually (lt_mem_nhds hpos)).mono fun _ hu _ => hu
  filter_upwards [h1,h2,(cp i).eventually (gt_mem_nhds hi)] with u hu hu' hneg
  refine ⟨hu, hneg, T u, div_pos_of_neg_of_neg (neg_neg_of_pos (hu i)) hneg, ?_, hu'⟩
  unfold T
  rw [coord_joint,div_mul_cancel₀ _ (show coord i (P u) < 0 from hneg).ne,add_neg_cancel]

private theorem near_line {i : Wall} {p q l h : ℝ} (hy : Inside (line p q l h))
    (hs : SimpleHit i (line p q l h) (wave p)) :
    ∀ᶠ u in 𝓝 q, Inside (line p u l h) ∧ SimpleHit i (line p u l h) (wave p) := by
  refine stable_hit (fun u => line p u l h) (fun _ => wave p) ?_
    (fun _ => continuousAt_const) hy hs
  intro j
  simp only [line,coord_joint,coord_mul]
  cases j <;> simp only [coord,wave,ray] <;> fun_prop

private theorem rational_angle {q : ℝ} {S : ℝ → Prop} (hs : ∀ᶠ u in 𝓝 q, S u) :
    ∃ (n : ℤ) (r : ℚ), S (angle n r) := by
  obtain ⟨n,h₁,h₂⟩ := strip q
  obtain ⟨a,b,⟨ha,hb⟩,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hb h₂)
  obtain ⟨x,hx⟩ := angle_surj (h₁.trans_lt hv) (lt_min_iff.mp hv').2
  have hx' : ∀ᶠ u in 𝓝 x, S (angle n u) := by
    apply (angle_cont n).continuousAt.eventually
    rw [hx]
    exact mem_of_superset (Ioo_mem_nhds (ha.trans hv) (lt_min_iff.mp hv').1) he
  obtain ⟨s,t,⟨hs',ht⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hx'
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (hs'.trans ht)
  exact ⟨n,r,h ⟨hr,hr'⟩⟩

/-- Positive rescaling of the starting point preserves the wall of first contact. -/
theorem scaled {i : Wall} {Y P : W} {c : ℝ} (hc : 0 < c)
    (hy : Inside Y) (hs : SimpleHit i Y P) :
    Inside (mulW c Y) ∧ SimpleHit i (mulW c Y) P := by
  obtain ⟨hi,t,ht,hz,hsep⟩ := hs
  have he (j : Wall) : coord j (joint (mulW c Y) P (c*t)) = c*coord j (joint Y P t) := by
    rw [coord_joint,coord_joint,coord_mul]
    ring
  refine ⟨?_,hi,c*t,mul_pos hc ht,by rw [he,hz,mul_zero],?_⟩
  · intro j
    rw [coord_mul]
    exact mul_pos hc (hy j)
  · intro j hj
    rw [he]
    exact mul_pos hc (hsep j hj)

private theorem waved (n : ℤ) (x : ℝ) : wave (angle n x) = unitDir (base.pt x) := by
  rw [wave_angle,←spin_one]
  simp [base,pt,num,den]

private theorem leg_scale {l h : ℝ} (hl : 0 < l) (hh : l < h)
    (m n : ℤ) (x r : ℝ) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧
      base.leg r x s = mulW c (line (angle m x) (angle n r) l h) := by
  have hv : base.Valid := by norm_num [base,Valid]
  have hx := base.height_pos hv x
  have hr := base.height_pos hv r
  have hh' := sub_pos.mpr hh
  refine ⟨height (base.pt r)/l, (height (base.pt r)/l)*(h-l)/height (base.pt x),
    by positivity, by positivity, ?_⟩
  rw [line,waved,waved]
  simp only [leg,unitDir,joint,mulW,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp

private theorem rational_start {i : Wall} {m : ℤ} {x : ℝ}
    (hi : coord i (wave (angle m x)) < 0) :
    ∃ (r : ℚ) (s : ℝ), 0 < s ∧ Inside (base.leg r x s) ∧
      SimpleHit i (base.leg r x s) (unitDir (base.pt x)) := by
  obtain ⟨Y,hy,hs⟩ := interior_start _ _ hi
  obtain ⟨q,_,l,hl,hh,he⟩ := Occ.line_of_interior (Y := Y)
    (hy .frame1) (hy .frame3) (hy .curvature) (angle m x)
  have hy' : Inside (line (angle m x) q l (height Y)) := by rwa [he]
  have hs' : SimpleHit i (line (angle m x) q l (height Y)) (wave (angle m x)) := by rwa [he]
  obtain ⟨n,r,hr,hr'⟩ := rational_angle (near_line hy' hs')
  obtain ⟨c,s,hc,hpos,heq⟩ := leg_scale hl hh m n x r
  refine ⟨r,s,hpos,?_⟩
  rw [heq,←waved m x]
  exact scaled hc hr hr'

private theorem compact_wall (i : Wall) : IsCompact {z : State | WallState i z} := by
  have he (P : Prop) (j : Fin 6) : IsClosed {z : State | P → z j = 0} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) continuous_const
  simp only [WallState,ofPred_and,ofPred_mem_eq]
  exact space_compact.inter_right ((isClosed_le continuous_const (continuous_apply _)).inter
    ((isClosed_eq (continuous_apply _) continuous_const).inter
      ((he _ _).inter ((he _ _).inter (he _ _)))))

private theorem angle_dense (p : ℝ) : ∃ᶠ u in 𝓝 p, u ∉ exceptional := by
  intro hn
  have he : exceptional ∈ 𝓝 p := hn.mono fun _ h => not_not.mp h
  exact (MeasureTheory.Measure.measure_pos_of_mem_nhds MeasureTheory.volume he).ne'
    (exceptional_countable.measure_zero _)

private def pair (i : Wall) (r p : ℝ) : ℝ × ℝ :=
  ((1-r)*X (wave p) + r*X (unitDir (reflect i (wave p))),
   (1-r)*Z (wave p) + r*Z (unitDir (reflect i (wave p))))

private theorem pair_cont {i : Wall} {p : ℝ} (hin : coord i (wave p) < 0) (r : ℝ) :
    ContinuousAt (pair i r) p := by
  have hh : height (reflect i (wave p)) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
      (doppler i _ _ (by linarith only [Real.sin_le_one p]) hin).1).ne'
  let a (u : ℝ) := (height (reflect i (wave u)))⁻¹
  have ha : ContinuousAt a p := by
    apply ContinuousAt.inv₀ (f := fun u => height (reflect i (wave u))) _ hh
    cases i <;> simp only [wave,ray,reflect,height] <;> fun_prop
  change ContinuousAt (fun u =>
    ((1-r)*X (wave u) + r*X (mulW (a u) (reflect i (wave u))),
     (1-r)*Z (wave u) + r*Z (mulW (a u) (reflect i (wave u))))) p
  cases i <;> simp only [wave,ray,reflect,X,Z,mulW] <;> fun_prop

private theorem close_chord {K : Set State} (hk : IsClosed K)
    {i : Wall} {p : ℝ} (hin : coord i (wave p) < 0)
    (h : ∃ᶠ u in 𝓝 p, Chord K i (wave u)) : Chord K i (wave p) := by
  intro r hr
  let f (z : State) := (z 0, z 1)
  have hc : IsClosed (f '' (K ∩ {z | WallState i z})) :=
    (((compact_wall i).inter_left hk).image (by unfold f; fun_prop)).isClosed
  have hf : ∃ᶠ u in 𝓝 p, pair i r u ∈ f '' (K ∩ {z | WallState i z}) := by
    refine h.mono ?_
    intro u hu
    obtain ⟨z,hk',hw,hx,hz⟩ := hu r hr
    exact ⟨z,⟨hk',hw⟩,Prod.ext hx hz⟩
  obtain ⟨z,⟨hk',hw⟩,he⟩ := hc.mem_of_frequently_of_tendsto hf (pair_cont hin r)
  exact ⟨z,hk',hw,congrArg Prod.fst he,congrArg Prod.snd he⟩

end Target

open Target

/-- Rational backward endpoints and nonquadratic forward endpoints suffice
for the chord property in every incoming direction, including the chart poles. -/
theorem all_chords {K : Set State} (hk : IsClosed K)
    (H : ∀ (i : Wall) (q : ℚ) (p : ℝ) (s : ℝ), Nonquad p → 0 < s →
      Inside (base.leg q p s) → SimpleHit i (base.leg q p s) (unitDir (base.pt p)) →
      Chord K i (unitDir (base.pt p))) (i : Wall) (p : ℝ)
    (hin : coord i (Transport.wave p) < 0) : Chord K i (Transport.wave p) := by
  have hc : Continuous (fun u => coord i (wave u)) := by
    cases i <;> simp only [coord,wave,ray] <;> fun_prop
  have he : ∀ᶠ u in 𝓝 p, coord i (wave u) < 0 :=
    hc.continuousAt.eventually (gt_mem_nhds hin)
  apply close_chord hk hin
  refine ((angle_dense p).and_eventually he).mono ?_
  rintro u ⟨hu,hu'⟩
  obtain ⟨m,x,hx,rfl⟩ := backward hu
  obtain ⟨r,s,hs,hy,hh⟩ := rational_start hu'
  rw [waved]
  exact H i r x s hx hs hy hh

/-- A missing chord and its simple hit persist under simultaneous
perturbations of the two projective endpoints at a fixed leg parameter. -/
theorem chord_open {K : Set State} (hk : IsClosed K) {i : Wall} {q p s : ℝ}
    (hi : Inside (base.leg q p s))
    (hh : SimpleHit i (base.leg q p s) (unitDir (base.pt p)))
    (hn : ¬ Chord K i (unitDir (base.pt p))) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (q,p), Inside (base.leg z.1 z.2 s) ∧
      SimpleHit i (base.leg z.1 z.2 s) (unitDir (base.pt z.2)) ∧
      ¬ Chord K i (unitDir (base.pt z.2)) := by
  have hit := stable_hit (x := (q,p)) (fun z => base.leg z.1 z.2 s)
    (fun z => unitDir (base.pt z.2)) (by
      intro j
      simp only [leg_coord]
      exact ((base.pt_cont j).comp continuous_fst).continuousAt.add
        (continuousAt_const.mul ((base.pt_cont j).comp continuous_snd).continuousAt))
    (by
      intro j
      simp only [←waved 0]
      cases j <;> simp only [coord,wave,ray] <;> have ha := angle_cont 0 <;> fun_prop)
    hi hh
  have hmiss : ∀ᶠ u in 𝓝 (angle 0 p), ¬ Chord K i (wave u) := by
    by_contra hf
    apply hn
    rw [←waved 0 p]
    exact close_chord hk (by rw [waved]; exact hh.1) hf
  have ha : ContinuousAt (fun z : ℝ × ℝ => angle 0 z.2) (q,p) :=
    ((angle_cont 0).comp continuous_snd).continuousAt
  filter_upwards [hit,ha.eventually hmiss] with z hz hz'
  exact ⟨hz.1,hz.2,by simpa only [waved] using hz'⟩

end Bianchi51
