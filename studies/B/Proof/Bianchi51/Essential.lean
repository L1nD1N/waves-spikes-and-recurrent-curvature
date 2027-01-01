module
public import Bianchi51.Common
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section
noncomputable section
namespace Bianchi51
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Occ
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

/-! Reduction from the symmetric closed-set saturation criterion to the
measure attractor. The criterion will be applied to compact sets of data
whose entire tails lie in a fixed closed target. -/

/-- A compact positive-volume subset of the open ratio chart contains a
positive-measure source with uniform escape and support bounds. -/
theorem compact_window {D : Set Vec} (hd : D ⊆ positiveData)
    (hc : IsCompact D) (hp : 0 < volume D) :
    ∃ W : Occ.Window univ, W.D ⊆ D := by
  have hp' : 0 < μ D := by
    by_contra! h
    have hn := (withDensity_apply_eq_zero' measurable_density.ennreal_ofReal.aemeasurable).mp
      (nonpos_iff_eq_zero.mp h)
    refine hp.ne' (measure_mono_null ?_ hn)
    exact fun x hx => ⟨(ENNReal.ofReal_pos.mpr (density_pos (hd hx))).ne',hx⟩
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (cont_total hd 0)
  let C := |L| + 8
  have hC : 8 ≤ C := by unfold C; linarith [abs_nonneg L]
  have h0 (x) (hx : x ∈ D) : total (orbit x 0) ≤ C := by
    have h := hL _ hx
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith [le_abs_self L,le_abs_self (total (orbit x 0))]
  have hf : μ D < ∞ := by
    refine (total_box (B := C) (M := C) (by linarith) (by linarith) ?_).trans_lt
      ENNReal.ofReal_lt_top
    intro x hx
    have ht := h0 x hx
    have hy := (log_bounds (sector (hd hx) _) ht).2.2.2.2
    rw [orbit_zero] at ht hy
    exact ⟨hd hx,ht,by linarith⟩
  have hae : D ≤ᵐ[μ] ⋃ n : ℕ, selected D (C+n) := by
    filter_upwards [ae_control hd hC hc.measurableSet h0] with x h hx
    obtain ⟨hclock,htiny⟩ := h hx
    obtain ⟨B,hB⟩ := escape_bound (hd hx) hclock
    obtain ⟨E,_,hE⟩ := support_growth ⟨x,hd hx⟩ htiny
    obtain ⟨n,hn⟩ := exists_nat_gt (max B E)
    obtain ⟨hb,he⟩ := max_lt_iff.mp hn
    refine mem_iUnion.mpr ⟨n,hx,fun t ht => ⟨?_,?_⟩⟩
    · linarith [hB t ht]
    · exact (hE t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have he : ∃ n : ℕ, 0 < μ (selected D (C+n)) := by
    by_contra! h
    exact hp'.not_ge ((measure_mono_ae hae).trans_eq
      (measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))))
  obtain ⟨n,h⟩ := he
  have hsub : selected D (C+n) ⊆ D := fun _ h => h.1
  refine ⟨⟨selected D (C+n), C+n, compact_selected hd hc _,
    fun x hx => ⟨⟨x,hd hx.1⟩,mem_univ _,rfl⟩,h,
    (measure_mono hsub).trans_lt hf, ?_, ?_,fun _ hx t ht => (hx.2 t ht).1,
    fun _ hx t ht => (hx.2 t ht).2⟩,hsub⟩
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro x hx
    exact (h0 x hx.1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- Each symmetric closed target trapping a positive-volume family
eventually contains all four single-transition strata. -/
theorem saturation_tail (h : Saturation) {K : Set State}
    (hc : IsClosed K) (hm : MapsTo flip K K) :
    ∀ᵐ x ∂volume, x ∈ positiveData → (∀ᶠ t : ℝ in atTop, orbit x t ∈ K) → singles ⊆ K := by
  let : LocallyCompactSpace Data := data_open.locallyCompactSpace
  let D (n : ℕ) := (Subtype.val : Data → Vec) '' (compactCovering Data n)
  have hd (n : ℕ) : D n ⊆ positiveData := by rintro _ ⟨d,_,rfl⟩; exact d.property
  have hc' (n : ℕ) : IsCompact (D n) :=
    (isCompact_compactCovering Data n).image continuous_subtype_val
  let tail (N : ℕ) : Set Vec := ⋂ t ∈ Ici (N:ℝ), (fun x => orbit x t) ⁻¹' K
  have ht (N : ℕ) : IsClosed (tail N) :=
    isClosed_biInter fun t _ => hc.preimage (continuous_orbit t)
  have hall (n N : ℕ) : ∀ᵐ x ∂volume, x ∈ D n ∩ tail N → singles ⊆ K := by
    by_cases hp : 0 < volume (D n ∩ tail N)
    · obtain ⟨W,hw⟩ := compact_window (inter_subset_left.trans (hd n))
        ((hc' n).inter_right (ht N)) hp
      exact Eventually.of_forall fun _ _ => h W N K hc hm
        (fun x hx t ht' => mem_iInter₂.mp (hw hx).2 t ht')
    · apply ae_iff.mpr
      refine measure_mono_null ?_ (nonpos_iff_eq_zero.mp (not_lt.mp hp))
      intro x hx
      by_contra hn
      exact hx (fun hx' => False.elim (hn hx'))
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hall n))] with x hx hpos he
  obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hpos⟩ : Data)
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  obtain ⟨N,hN⟩ := exists_nat_gt T
  exact hx n N ⟨⟨⟨x,hpos⟩,hn,rfl⟩,mem_iInter₂.mpr fun t ht' => hT t (hN.le.trans ht')⟩

@[simp] theorem flip_twice (z : State) : flip (flip z) = z := by
  ext i
  fin_cases i <;> simp [flip]

theorem continuous_flip : Continuous flip := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [flip] <;> fun_prop

theorem flip_singles : MapsTo flip singles singles := by
  rw [singles_exact]
  rintro z ⟨⟨hg,hc⟩,hr,ha,hb,hn,hbn⟩
  refine ⟨⟨?_,?_⟩,hr,ha,?_,?_,?_⟩
  · simpa [gauss,flip] using hg
  · simpa [codazzi,flip] using hc
  · simp [flip,hb]
  · simp [flip,hn]
  · simp [flip,hbn]

/-- Simultaneous coverage for almost every individual orbit after adding
its image under the signed symmetry. No union over initial data is needed. -/
theorem saturation_ae (h : Saturation) :
    ∀ᵐ x ∂volume, x ∈ luData →
      omegaSet (orbit x) ∪ flip '' omegaSet (orbit x) = singles := by
  let K (U : Set State) := Uᶜ ∩ flip ⁻¹' Uᶜ
  have hall (U : Set State) (hu : U ∈ countableBasis State) :
      ∀ᵐ x ∂volume, x ∈ positiveData →
        (∀ᶠ t : ℝ in atTop, orbit x t ∈ K U) → singles ⊆ K U := by
    have hc := (isOpen_of_mem_countableBasis hu).isClosed_compl
    apply saturation_tail h (hc.inter (hc.preimage continuous_flip))
    intro z hz
    exact ⟨hz.2,show flip (flip z) ∈ Uᶜ by rw [flip_twice]; exact hz.1⟩
  filter_upwards [good_full,(ae_ball_iff (countable_countableBasis State)).mpr hall]
    with x hx hU hd
  have hg := hx hd
  have hl := single_limits hg
  refine Subset.antisymm (union_subset hl ?_) ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact flip_singles (hl hz)
  intro z hz
  by_contra hn
  have ha : ¬MapClusterPt z atTop (orbit x) := fun hp => hn (Or.inl hp)
  have hb : ¬MapClusterPt z atTop (flip ∘ orbit x) := by
    intro hp
    have hp' : MapClusterPt (flip z) atTop (orbit x) := by
      simpa only [Function.comp_def,flip_twice] using
        hp.continuousAt_comp continuous_flip.continuousAt
    exact hn (Or.inr ⟨flip z,hp',flip_twice z⟩)
  rw [mapClusterPt_iff_frequently] at ha hb
  obtain ⟨V,hV,hv⟩ := not_forall₂.mp ha
  obtain ⟨W,hW,hw⟩ := not_forall₂.mp hb
  obtain ⟨U,hu,hz',hsub⟩ := (isBasis_countableBasis State).mem_nhds_iff.mp
    (inter_mem hV hW)
  have ht : ∀ᶠ t : ℝ in atTop, orbit x t ∈ K U := by
    filter_upwards [not_frequently.mp hv,not_frequently.mp hw] with t ht ht'
    exact ⟨fun h => ht (hsub h).1,fun h => ht' (hsub h).2⟩
  exact (hU U hu hg.1 ht hz).1 hz'

/-- The state symmetry changes precisely the second and third ratio. -/
def flipVec (x : Vec) : Vec := ![x 0, -x 1, -x 2, x 3]

theorem flipVec_preserving : MeasurePreserving flipVec volume volume := by
  let f : Fin 4 → ℝ → ℝ := ![id,Neg.neg,Neg.neg,id]
  have he : flipVec = fun x i => f i (x i) := by
    ext x i
    fin_cases i <;> rfl
  rw [he]
  refine volume_preserving_pi (α' := fun _ => ℝ) (β' := fun _ => ℝ) (f := f) ?_
  intro i
  fin_cases i
  · exact MeasurePreserving.id _
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id _

theorem stateOf_flipVec (x : Vec) : stateOf (flipVec x) = flip (stateOf x) := by
  have he : lead (flipVec x) = lead x := by simp [lead,flipVec]
  have hw : weight (flipVec x) = weight x := by
    simp only [weight,mass,he]
    simp [flipVec]
  ext i
  fin_cases i <;> simp only [stateOf,recover,hw,he] <;> simp [flip,flipVec]

/-- Equivariance follows from uniqueness for the signed polynomial system. -/
theorem orbit_flipVec (x : Vec) : orbit (flipVec x) = flip ∘ orbit x := by
  have hg : IsOrbit (flip ∘ orbit x) := by
    intro t
    apply hasDerivAt_pi.mpr
    intro i
    have H := (orbit_path x).at_i t
    fin_cases i
    · simpa [Function.comp_def,flip,field,radial] using H 0
    · simpa [Function.comp_def,flip,field,radial] using H 1
    · simpa [Function.comp_def,flip,field,radial] using H 2
    · convert! (H 3).neg using 1
      simp [flip,field,radial]
      ring
    · convert! (H 4).neg using 1
      simp [flip,field,radial]
      ring
    · simpa [Function.comp_def,flip,field,radial] using H 5
  apply (orbit_path _).ode.unique (t := 0) hg
  rw [Function.comp_apply,orbit_zero,orbit_zero,stateOf_flipVec]

theorem paired_limits (x : Vec) :
    omegaSet (orbit x) ∪ flip '' omegaSet (orbit x) =
    omegaSet (orbit x) ∪ omegaSet (orbit (flipVec x)) := by
  rw [orbit_flipVec]
  congr 1
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact MapClusterPt.continuousAt_comp continuous_flip.continuousAt hp
  · intro hz
    have hp : MapClusterPt z atTop (flip ∘ orbit x) := hz
    refine ⟨flip z,?_,flip_twice z⟩
    change MapClusterPt (flip z) atTop (orbit x)
    simpa only [Function.comp_def,flip_twice] using
      hp.continuousAt_comp continuous_flip.continuousAt

/-- Every full set already realizes all the single states in its union
of limits. This lower inclusion needs no closure. -/
theorem singles_subset_limitsFrom (h : Saturation) {G : Set InitialState}
    (hG : volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' G} = 0) :
    singles ⊆ limitsFrom G := by
  have ha : ∀ᵐ x ∂volume, x ∈ luData → stateOf x ∈ Subtype.val '' G := by
    refine ae_iff.mpr (measure_mono_null ?_ hG)
    intro x hx
    exact not_imp.mp hx
  have hb := flipVec_preserving.quasiMeasurePreserving.ae ha
  have he : ∀ᵐ x ∂volume, x ∈ positiveData → singles ⊆ limitsFrom G := by
    filter_upwards [ha,hb,saturation_ae h] with x hx hx' hs hd
    have hu : x ∈ luData := (show 0 < x 3 from hd).le
    have hu' : flipVec x ∈ luData := hu
    have step {y : Vec} (hy : stateOf y ∈ Subtype.val '' G) :
        omegaSet (orbit y) ⊆ limitsFrom G := by
      obtain ⟨d,hd,he⟩ := hy
      exact fun _ hp => ⟨d,hd,orbit y,(orbit_zero y).trans he.symm,
        (equations_match _).mpr (orbit_path _),hp⟩
    rw [← hs hu,paired_limits]
    exact union_subset (step (hx hu)) (step (hx' hu'))
  by_contra hn
  have hp := data_open.measure_pos volume (show positiveData.Nonempty from
    ⟨fun _ => 1,show (0:ℝ) < 1 from zero_lt_one⟩)
  refine hp.ne' (measure_mono_null ?_ (ae_iff.mp he))
  exact fun _ hx hh => hn (hh hx)

/-- The essential measure attractor equals the signed single-transition
set, conditional only on the closed-set saturation criterion. -/
theorem essential_eq (h : Saturation) : essential = singles := by
  refine Subset.antisymm ?_ ?_
  · obtain ⟨G,hG,hsub⟩ := source_measure
    exact fun _ hp => hsub (mem_iInter₂.mp hp G hG)
  · intro p hp
    exact mem_iInter₂.mpr fun _ hG => subset_closure (singles_subset_limitsFrom h hG hp)

end Bianchi51
