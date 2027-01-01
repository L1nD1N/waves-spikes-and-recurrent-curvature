module
public import Bianchi51.Main

@[expose] public section
noncomputable section
namespace Bianchi51
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Set Filter MeasureTheory
open scoped Topology

/-! The two fixed strata of the joint sign symmetry are seen by
individual solutions. A rational parametrization gives arbitrarily
nearby distinct Kasner points, including at the Taub points. -/

namespace Contact

def turn (p : State) (t : ℝ) : State :=
  ![((1-3*t^2)*p 0 - 2*t*(p 0+2*p 1))/(1+3*t^2),
    ((1-3*t^2)*p 1 + 2*t*(2*p 0+p 1))/(1+3*t^2),0,0,0,0]

theorem continuous_turn (p : State) : Continuous (turn p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop (disch := intro t; positivity)

variable {p : State}

theorem turn_zero (hp : p ∈ kasnerCircle) : turn p 0 = p := by
  obtain ⟨⟨_,h5,h4⟩,h2,h3⟩ := hp
  funext i
  fin_cases i <;> simp [turn,h2,h3,h4,h5]

theorem ellipse (hp : p ∈ kasnerCircle) : p 0^2+p 0*p 1+p 1^2 = 3 := by
  obtain ⟨⟨⟨hg,_⟩,h5,h4⟩,h2,h3⟩ := hp
  rw [gauss,h2,h3,h4,h5] at hg
  linarith only [hg]

theorem turn_mem (hp : p ∈ kasnerCircle) (t : ℝ) : turn p t ∈ kasnerCircle := by
  refine ⟨⟨⟨?_,?_⟩,rfl,rfl⟩,rfl,rfl⟩
  · have hd : 0 < 1+3*t^2 := by positivity
    simp [gauss,turn]
    field_simp
    linear_combination (1+3*t^2)^2 * ellipse hp
  · simp [codazzi,turn]

theorem turn_ne (hp : p ∈ kasnerCircle) {t : ℝ} (ht : 0 < t) : turn p t ≠ p := by
  have hd : 0 < 1+3*t^2 := by positivity
  have he : p 0*turn p t 1 - turn p t 0*p 1 = 12*t/(1+3*t^2) := by
    simp [turn]
    field_simp
    linear_combination 4*t*ellipse hp
  intro h
  rw [h,sub_self] at he
  exact (show 0 < 12*t/(1+3*t^2) by positivity).ne he

end Contact

theorem kasner_nonisolated {p : State} (hp : p ∈ kasnerCircle) (U : Set State)
    (hU : U ∈ 𝓝 p) : ∃ q ∈ U, q ≠ p ∧ q ∈ kasnerCircle := by
  have h : Tendsto (Contact.turn p) (𝓝[>] 0) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((Contact.continuous_turn p).tendsto' 0 p (Contact.turn_zero hp))
  obtain ⟨t,ht,hu⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (h.eventually hU)).exists
  exact ⟨_,hu,Contact.turn_ne hp ht,Contact.turn_mem hp t⟩

theorem fixed_strata {L : Set State} (h : L ∪ flip '' L = singles) :
    kasnerCircle ∪ frameR1 ⊆ L := by
  intro p hp
  have hs : p ∈ singles := Or.inl (Or.inl hp)
  have he : flip p = p := by
    have hz : p 3 = 0 ∧ p 4 = 0 := by
      rcases hp with hp | hp <;> exact ⟨hp.2.2,hp.1.2.2⟩
    funext j
    fin_cases j <;> simp [flip,hz.1,hz.2]
  rw [← h] at hs
  rcases hs with hl | ⟨q,hq,rfl⟩
  · exact hl
  · rw [flip_twice] at he
    exact he ▸ hq

/-- Almost every datum has all Kasner and first frame states as
past accumulation points of its own complete solution. Every Kasner
point is approached by other Kasner points in that same limit set. -/
theorem kasner_contact :
    ∀ᵐ y ∂volume, y ∈ luData →
      ∀ g : ℝ → State, g 0 = stateOf y → LUOrbit g →
        kasnerCircle ∪ frameR1 ⊆ omegaSet g ∧
        ∀ p ∈ kasnerCircle, ∀ U ∈ 𝓝 p,
          ∃ q ∈ U, q ≠ p ∧ q ∈ kasnerCircle ∧ q ∈ omegaSet g := by
  filter_upwards [typical_attractor] with y hy hd g hg ho
  have h : kasnerCircle ∪ frameR1 ⊆ omegaSet g := by
    rw [(solution_iff y g).mp ⟨hg,ho⟩]
    exact fixed_strata (hy hd)
  refine ⟨h,fun p hp U hU => ?_⟩
  obtain ⟨q,hq,hn,hk⟩ := kasner_nonisolated hp U hU
  exact ⟨q,hq,hn,hk,h (Or.inl hk)⟩

end Bianchi51
