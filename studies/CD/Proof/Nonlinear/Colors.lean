module
public import Nonlinear.Tensor
public import Nonlinear.Tidal

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Gate Ehlers

/-! Spatial profiles of a single, exactly transformed solution. Positions
are measured in the group coordinate. The real part of the denominator
vanishes on a moving center. Its escape to the left is part of the result. -/

variable {x : Bianchi32.Data} {b ε : ℝ} {T : ℕ → ℝ}

def phaseModel (r : ℝ) := ((r : ℂ) - Complex.I) / ((r : ℂ) + Complex.I)

theorem phase_values :
    phaseModel 0 = -1 ∧ phaseModel (-1) = Complex.I ∧ phaseModel 1 = -Complex.I := by
  have hn (r : ℝ) : (r : ℂ) + Complex.I ≠ 0 := by
    intro he
    simpa using congrArg Complex.im he
  refine ⟨(div_eq_iff (hn 0)).mpr ?_, (div_eq_iff (hn (-1))).mpr ?_,
    (div_eq_iff (hn 1)).mpr ?_⟩ <;> simp [mul_add,neg_mul,sub_eq_add_neg,add_comm]

theorem invariant_focus
    (ho : Tendsto (fun j => orbit x.val (T j)) atTop (𝓝 (frameCenter b)))
    (hs : 0 < ε*b) (r : ℝ) :
    Tendsto (fun j => invariants x ε (T j) (Focus.ξ x ε (T j) r)) atTop
      (𝓝 (Wedge.scalars (limitJet (frameCenter b) (phaseModel r)))) := by
  have hp : Tendsto (fun j => Ehlers.phase ε (seedGroupZ x (T j) (Focus.ξ x ε (T j) r))) atTop
      (𝓝 (phaseModel r)) :=
    tendsto_const_nhds.congr' ((Focus.phase_eventually x ho hs r).mono fun _ he => he.symm)
  have hjet := transformedJet_limit x ε ho rfl rfl (by norm_num [frameCenter]) hp
  exact Wedge.scalars_smooth.continuous.continuousAt.tendsto.comp hjet

/-- A scaled width, a full four-component profile and both quadratic
Weyl contractions on three sample curves. -/
def SpatialFocus (x : Bianchi32.Data) (ε b : ℝ) (T : ℕ → ℝ) : Prop :=
  let loc (j : ℕ) (r : ℝ) := Focus.ξ x ε (T j) r
  let value (r : ℝ) (j : ℕ) := invariants x ε (T j) (loc j r)
  Tendsto (fun j => loc j 0) atTop atBot ∧
  (∀ r : ℝ,
    Tendsto (fun j => (loc j r - loc j 0)/orbit x.val (T j) 5) atTop
      (𝓝 (r/(2*Real.sqrt 3*b))) ∧
    Tendsto (fun j => loc j r - loc j 0) atTop (𝓝 0) ∧
    Tendsto (fun j => reading x ε (T j) (loc j r)) atTop
      (𝓝 (Ehlers.spin (phaseModel r) ![-1, Real.sqrt 3*b, 0, 0])) ∧
    Tendsto (value r) atTop (𝓝 (Wedge.scalars (limitJet (frameCenter b) (phaseModel r))))) ∧
  Tendsto (value 0) atTop (𝓝 (210,0)) ∧
  Tendsto (value (-1)) atTop (𝓝 (-12,-102)) ∧
  Tendsto (value 1) atTop (𝓝 (-12,102))

theorem spatial_focus (hx : Typical x.val) (hb : b = 1 ∨ b = -1)
    (ht : Tendsto T atTop atTop)
    (ho : Tendsto (fun j => orbit x.val (T j)) atTop (𝓝 (frameCenter b)))
    (hs : 0 < ε*b) : SpatialFocus x ε b T := by
  obtain ⟨hw,_⟩ := seed_limits x hx.clock
  obtain ⟨h0,hl,hr⟩ := frame_colors hb
  obtain ⟨p0,pl,pr⟩ := phase_values
  refine ⟨Focus.center x ho hs (hw.comp ht), ?_, ?_, ?_, ?_⟩
  · intro r
    have hu := Focus.width x ho hs r
    refine ⟨hu, ?_, Focus.transfer_U x ho hs r, invariant_focus ho hs r⟩
    have ha : Tendsto (fun j => orbit x.val (T j) 5) atTop (𝓝 0) :=
      ho.apply_nhds 5
    have hv := hu.mul ha
    rw [mul_zero] at hv
    refine hv.congr' (Eventually.of_forall fun j => ?_)
    exact div_mul_cancel₀ _ (a_pos (orbit_path x.val) (orbit_pos x.val) (T j)).ne'
  · simpa only [p0,h0] using invariant_focus ho hs 0
  · simpa only [pl,hl] using invariant_focus ho hs (-1)
  · simpa only [pr,hr] using invariant_focus ho hs 1

/-- One background sequence works for a whole half-line of parameters. -/
theorem recurrent_focus (hx : Typical x.val) :
    ∃ (b : ℝ) (T : ℕ → ℝ), (b = 1 ∨ b = -1) ∧ Tendsto T atTop atTop ∧
      ∀ ε : ℝ, 0 < ε*b → Exact x ε ∧ SpatialFocus x ε b T := by
  obtain ⟨b,hb,T,ht,ho⟩ := hx.turn
  exact ⟨b,T,hb,ht,fun ε he => ⟨exact_solution x ε, spatial_focus hx hb ht ho he⟩⟩

end Nonlinear
