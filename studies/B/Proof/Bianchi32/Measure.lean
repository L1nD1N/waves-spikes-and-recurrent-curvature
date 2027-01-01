module
public import Bianchi32.MeasureLimits

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Occ
open scoped Topology

/-- All four signed observables in the almost-everywhere corollary. -/
def Vanishes (g : ℝ → State) : Prop :=
  Tendsto (fun t => g t 5) atTop (𝓝 0) ∧
  Tendsto (fun t => g t 2 * g t 3) atTop (𝓝 0) ∧
  Tendsto (fun t => g t 2 * g t 4) atTop (𝓝 0) ∧
  Tendsto (fun t => g t 3 * g t 4) atTop (𝓝 0)

theorem vanishes_of_single {x : Vec} (h : x ∈ goodData) : Vanishes (orbit x) := by
  have H := single_limits h
  rw [singles_exact] at H
  exact ⟨(orbit_path x).lim_val (continuous_apply 5) (fun _ hp => (H hp).2.2.1),
    (orbit_path x).lim_val ((continuous_apply 2).mul (continuous_apply 3))
      (fun _ hp => (H hp).2.2.2.1),
    (orbit_path x).lim_val ((continuous_apply 2).mul (continuous_apply 4))
      (fun _ hp => (H hp).2.2.2.2.1),
    (orbit_path x).lim_val ((continuous_apply 3).mul (continuous_apply 4))
      (fun _ hp => (H hp).2.2.2.2.2)⟩

theorem measure_equations :
    ∀ᵐ x ∂volume, x ∈ luData →
      (∃! g : ℝ → State, g 0 = stateOf x ∧ LUOrbit g) ∧
      ∀ g : ℝ → State, g 0 = stateOf x → LUOrbit g →
        Vanishes g ∧ omegaSet g ⊆ singles := by
  filter_upwards [good_full] with x hx hd
  refine ⟨⟨orbit x,(solution_iff _ _).mpr rfl, fun g hg => (solution_iff _ _).mp hg⟩,?_⟩
  intro g h0 hg
  rw [(solution_iff _ _).mp ⟨h0,hg⟩]
  exact ⟨vanishes_of_single (hx hd),single_limits (hx hd)⟩

/-- Full four-volume on the ratio chart. No assertion about intrinsic
three-dimensional volume on the boundary of the chart. -/
theorem measure_inclusion :
    ∃ G : Set Vec, MeasurableSet G ∧ G ⊆ positiveData ∧ volume (luData \ G) = 0 ∧
      (∀ x ∈ G, Vanishes (orbit x)) ∧
      closure (⋃ x ∈ G, omegaSet (orbit x)) ⊆ singles := by
  let E := luData \ goodData
  have hn : volume E = 0 := by
    apply measure_mono_null _ (ae_iff.mp good_full)
    exact fun _ h h' => h.2 (h' h.1)
  let G := luData \ toMeasurable volume E
  have hg (x) (hx : x ∈ G) : x ∈ goodData := by
    by_contra hb
    exact hx.2 (subset_toMeasurable volume E ⟨hx.1,hb⟩)
  have hd : MeasurableSet luData :=
    (isClosed_le continuous_const (continuous_apply (3 : Fin 4))).measurableSet
  refine ⟨G,hd.diff (measurableSet_toMeasurable _ _),fun x hx => (hg x hx).1,?_,
    fun x hx => vanishes_of_single (hg x hx),?_⟩
  · apply measure_mono_null _ ((measure_toMeasurable (μ := volume) E).trans hn)
    exact fun x hx => by by_contra h; exact hx.2 ⟨hx.1,h⟩
  · exact closure_minimal (iUnion₂_subset fun x hx => single_limits (hg x hx)) singles_closed

/-- The state-space formulation, using the pullback of the exceptional
set to the four global ratios to specify the measure class. -/
theorem source_measure :
    ∃ H : Set InitialState, volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' H} = 0 ∧
      closure (limitsFrom H) ⊆ singles := by
  obtain ⟨G,_,hp,hn,_,hc⟩ := measure_inclusion
  let H : Set InitialState := {d | ratios d.val ∈ G}
  refine ⟨H,?_,closure_minimal ?_ singles_closed⟩
  · apply measure_mono_null _ hn
    intro x hx
    refine ⟨hx.1,fun h => hx.2 ⟨⟨stateOf x,lu_chart.mapsTo hx.1⟩,?_,rfl⟩⟩
    change ratios (stateOf x) ∈ G
    rwa [ratios_stateOf]
  · rintro p ⟨d,hd,g,h0,hg,hp'⟩
    have he := stateOf_ratios ((allowed_iff _).mp d.property.1) d.property.2.1
    rw [(solution_iff (ratios d.val) g).mp ⟨h0.trans he.symm,hg⟩] at hp'
    exact hc (subset_closure (mem_iUnion₂_of_mem (show ratios d.val ∈ G from hd) hp'))

theorem mixed_null :
    volume (Subtype.val '' {d : Data | ∃ q ∈ omegaSet (orbit d.val),
      q ∈ mixedR1N ∧ 1/16 ≤ strength q}) = 0 := by
  apply measure_mono_null _ (ae_iff.mp good_full)
  rintro x ⟨d,⟨q,hq,_,hs⟩,rfl⟩ h
  have he := single_zero (single_limits (h (show 0 < d.val 3 from d.property).le) hq)
  linarith

theorem category_measure_split :
    (¬∃ H : Set InitialState, H ∈ residual InitialState ∧ closure (limitsFrom H) ⊆ singles) ∧
    (∃ H : Set InitialState, volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' H} = 0 ∧
      closure (limitsFrom H) ⊆ singles) :=
  ⟨source_refutation, source_measure⟩

/-- The dense intersection of open sets in the topological theorem has zero volume. -/
theorem late_intersection_null :
    volume (Subtype.val '' (⋂ N : ℕ, near N)) = 0 :=
  measure_mono_null (image_mono (fun d hd => main.2.2.2.1 d hd)) mixed_null

theorem repeats_null {ε : ℝ} (he : 0 < ε) :
    volume (Subtype.val '' repeats ε) = 0 := by
  apply measure_mono_null _ (ae_iff.mp good_full)
  rintro x ⟨d,hd,rfl⟩ h
  obtain ⟨q,hq,hl⟩ := limit_strength hd
  exact he.not_ge (hl.trans_eq (single_zero
    (single_limits (h (show 0 < d.val 3 from d.property).le) hq)))

end Bianchi32
