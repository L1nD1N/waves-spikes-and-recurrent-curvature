module
public import Bianchi32.Sampling
public import Bianchi32.Continuation

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter

/-- Theorem 1 for the strictly positive sector, without analytic
hypotheses. The time in the dynamical system increases towards the past.
The last two clauses concern Baire genericity. -/
theorem main :
    (∀ N : ℕ, IsOpen (near N) ∧ Dense (near N)) ∧
    IsGδ (⋂ N : ℕ, near N) ∧ Dense (⋂ N : ℕ, near N) ∧
    (∀ d ∈ ⋂ N : ℕ, near N,
      ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q) ∧
    (IsGδ (repeats (1/16)) ∧ Dense (repeats (1/16))) ∧
    (∀ G : Set Data, (∀ d ∈ G, omegaSet (orbit d.val) ⊆ singles) → IsMeagre G) ∧
    ¬ BaireInclusion :=
  Transport.main_of_estimates Transport.sampling Transport.continuation

/-- The mixed event holds on a residual subset of positive data. -/
theorem residual_mixed :
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q} ∈
      residual Data :=
  (Transport.topological_reduction Transport.sampling Transport.continuation).2.1

/-- Refutation of the four-stratum inclusion under the residual-set
interpretation of genericity. No measure-generic assertion is made. -/
theorem baire_refutation : ¬ BaireInclusion := main.2.2.2.2.2.2


/-- The same mixed-limit statement in the source formulation, with
existence, uniqueness and the past cluster point spelled out. -/
theorem mixed_for_equations :
    {d : Data | (∃! g : ℝ → State, g 0 = stateOf d.val ∧ LUOrbit g) ∧
      ∀ g : ℝ → State, g 0 = stateOf d.val → LUOrbit g →
        ∃ q : State, MapClusterPt q atTop g ∧
          ((q ∈ space ∧ q 5 = 0 ∧ q 3 = 0 ∧ q 4 ≠ 0) ∧ 0 < q 2) ∧
          1/16 ≤ |q 2 * q 4|} ∈ residual Data := by
  apply mem_of_superset residual_mixed
  rintro d ⟨q,hq,hm,hs⟩
  have he (g : ℝ → State) (h0 : g 0 = stateOf d.val) (hg : LUOrbit g) :
      g = orbit d.val :=
    ((equations_match g).mp hg).ode.unique (orbit_path d.val).ode
      (h0.trans (orbit_zero d.val).symm)
  refine ⟨⟨orbit d.val,⟨orbit_zero _,(equations_match _).mpr (orbit_path _)⟩,
    fun g h => he g h.1 h.2⟩,?_⟩
  intro g h0 hg
  rw [he g h0 hg]
  exact ⟨q,hq,hm,hs⟩

end Bianchi32

