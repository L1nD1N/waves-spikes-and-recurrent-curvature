module
public import Bianchi32.Return

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Lane
open scoped Topology

/-! The missing two coordinates tend to zero along the selected cut times.
This deduction does not invoke generic attraction to the full six strata. -/
variable {f : ℝ → State} {t : ℝ}

theorem approach_speed {q : State} (hs : q ∈ space) (ha : 0 < q 5)
    (h1 : frame.slope q < -3/4) (h3 : curve.slope q < -3/4) : 2 < du q := by
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le
  have hρ : radial q ≤ ee q := by
    rw [rho_eq ha]
    exact mul_le_of_le_one_left he (by linarith [sphere hs ha, sq_nonneg (zz q),sq_nonneg (q 2)])
  simp only [Lane.slope] at h1 h3
  unfold du
  linarith

theorem approach_growth (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) (hc : CutAt f t) :
    2*t < uu (f t) ∧ level (f 0) ≤ 8*t := by
  have hd := fun s => derivU h (ha s)
  have hcont : Continuous (fun t => uu (f t)) :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  obtain ⟨w,hw,heq⟩ := exists_hasDerivAt_eq_slope (fun s => uu (f s))
    (fun s => du (f s)) hc.1 hcont.continuousOn (fun s _ => hd s)
  have h1 := frame.stays_negative h ha hr hw.1.le hi.2.2.1 (fun _ hs =>
    (cut_bounds hc ⟨hs.1,hs.2.trans hw.2.le⟩).1)
  have h3 := curve.stays_negative h ha hr hw.1.le hi.2.2.2 (fun _ hs =>
    (cut_bounds hc ⟨hs.1,hs.2.trans hw.2.le⟩).2)
  have hu := approach_speed (h.stays w) (ha w) h1 h3
  rw [heq,sub_zero,lt_div_iff₀ hc.1] at hu
  refine ⟨by linarith [(walls_nonneg (h.stays 0) (hr 0) (ha 0)).2.1],?_⟩
  have hm := (frame.travel h ha hr hc.1.le hi.2.2.1 (fun _ hs => (cut_bounds hc hs).1)).1
  have hv := (curve.travel h ha hr hc.1.le hi.2.2.2 (fun _ hs => (cut_bounds hc hs).2)).1
  simp only [logWall] at hm hv
  have hx := hc.2.1
  unfold level at hx ⊢
  rcases min_choice (mm (f t)) (vv (f t)) with h|h
  · linarith only [h,hm,hx,min_le_left (mm (f 0)) (vv (f 0))]
  · linarith only [h,hv,hx,min_le_right (mm (f 0)) (vv (f 0))]

theorem boundary_control {N : ℕ} (h : Path f) (ha : ∀ s, 0 < f s 5)
    (hr : ∀ s, 0 < f s 2) (hi : start (f 0)) (hc : CutAt f t)
    (hl : 8*(N:ℝ) < level (f 0)) :
    Bsq (f t) < Real.exp (-(N:ℝ)) := by
  obtain ⟨hu,hh⟩ := approach_growth h ha hr hi hc
  rw [←Real.log_lt_iff_lt_exp (Bsq_pos (ha t))]
  unfold uu at hu
  linarith [hc.1]

def near (N : ℕ) : Set Data := {d | ∃ t : ℝ, N < t ∧
  1/16 < amplitude d t ∧ Bsq (orbit d.val t) < Real.exp (-(N:ℝ))}

@[fun_prop] theorem continuous_Bsq : Continuous Bsq := by unfold Bsq; fun_prop

theorem open_near (N : ℕ) : IsOpen (near N) := by
  rw [isOpen_iff_mem_nhds]
  rintro d ⟨t,ht,ha,hb⟩
  have hc : Continuous (fun x : Data => amplitude x t) :=
    continuous_strength.comp ((continuous_orbit t).comp continuous_subtype_val)
  have hu : Continuous (fun x : Data => Bsq (orbit x.val t)) :=
    continuous_Bsq.comp ((continuous_orbit t).comp continuous_subtype_val)
  exact mem_of_superset (((isOpen_lt continuous_const hc).inter
    (isOpen_lt hu continuous_const)).mem_nhds ⟨ha,hb⟩) (fun x hx => ⟨t,ht,hx⟩)

theorem limit_near {d : Data} (h : d ∈ ⋂ N : ℕ, near N) :
    ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q := by
  choose t ht ha hb using show ∀ N : ℕ, ∃ t : ℝ, N < t ∧
      1/16 < amplitude d t ∧ Bsq (orbit d.val t) < Real.exp (-(N:ℝ)) from mem_iInter.mp h
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n => (ht n).le) tendsto_natCast_atTop_atTop
  obtain ⟨q,hq,φ,hφ,hlim⟩ := space_compact.tendsto_subseq
    (x := fun n => orbit d.val (t n)) (fun n => (orbit_path _).stays _)
  have hacc : q ∈ omegaSet (orbit d.val) :=
    MapClusterPt.of_comp (htend.comp hφ.tendsto_atTop) hlim.mapClusterPt
  have hl : 1/16 ≤ strength q := ge_of_tendsto
    (continuous_strength.continuousAt.tendsto.comp hlim) (.of_forall fun n => (ha (φ n)).le)
  have hz : Bsq q ≤ 0 := le_of_tendsto_of_tendsto'
    (continuous_Bsq.continuousAt.tendsto.comp hlim)
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))) (fun n => (hb (φ n)).le)
  have hr : 0 ≤ q 2 := by
    have hr0 : 0 ≤ orbit d.val 0 2 := by
      rw [orbit_zero]
      exact (mul_pos (weight_pos d.val) d.property).le
    exact ge_of_tendsto ((continuous_apply 2 : Continuous (fun q : State => q 2)).continuousAt.tendsto.comp
      hlim) (.of_forall fun n => lu_nonneg (orbit_path _) hr0 _)
  have hr' : q 2 ≠ 0 := by
    intro he; simp [strength,he] at hl; linarith
  have hn : q 4 ≠ 0 := by
    intro he; simp [strength,he] at hl; linarith
  unfold Bsq at hz
  exact ⟨q,hacc,⟨⟨hq,by nlinarith [sq_nonneg (q 3)],by nlinarith [sq_nonneg (q 5)],hn⟩,
    lt_of_le_of_ne hr (Ne.symm hr')⟩,hl⟩

end Bianchi32
