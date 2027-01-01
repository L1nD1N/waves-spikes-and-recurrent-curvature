module
public import Transition.CurvedGeometry
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Filter Set InteriorSeed
open scoped Real Topology

/-! The three observations are made using one physical propagator in
the same window as the uniform transfer theorem. -/

variable {L ε : ℝ} {b : ℝ → Shear.Frame}

structure Experiment (L ε : ℝ) (b : ℝ → Shear.Frame) (q : VI)
    (A : ℝ → Base ℝ) (R : ℝ → ℝ) (P : ℝ → Uniform.Op) : Prop where
  cuts : Cuts L
  window : Window (3/2) L ε b q A R
  actual : Physical (3/2) (Weyl.frequency L) L ε b (Clock.matched L A R) P
  input : let B := Clock.matched L A R
          (B (-L)).toComplex.coords (mode L B P (-L)) = canonical (Weyl.frequency L) (-L)
  bounds : 1/6 ≤ ‖canonical (Weyl.frequency L) (-L)‖ ∧
    ‖canonical (Weyl.frequency L) (-L)‖ ≤ 2*Weyl.inputBound
  admissible : ∀ t ∈ Icc (-L) L, (Clock.matched L A R t).toComplex.Admissible
    (freq (Weyl.frequency L)) (mode L (Clock.matched L A R) P t)
  readings : Observed L ε (Clock.matched L A R) P

theorem experiment_radius (hb : Joint.Basis (3/2) b) (hε : 0 < ε)
    (hc : Cuts L) (hp : Prepared (3/2) L ε b) :
    ∃ δ > 0, ∀ {q : VI} {A : ℝ → Base ℝ} {R : ℝ → ℝ} {η : ℝ},
      Visit (3/2) q A → Clock.Evolution L A → η ≤ δ → Clock.Close (3/2) (3/2) L η A R →
      Clock.error (3/2) L η ≤ 1/2 → ∃ P, Experiment L ε b q A R P := by
  obtain ⟨r,hr,W⟩ := window_radius hb hε hc.length hp
  obtain ⟨s,hs,O⟩ := observation_radius hc hε
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro q A R η hv he hη hnear herr
  have hw := W hv he (hη.trans (min_le_left _ _)) hnear herr
  let k := Weyl.frequency L
  let B := Clock.matched L A R
  obtain ⟨P,hP⟩ := hw.waves k (freq_pos L)
  obtain ⟨Q,hQ⟩ := exists_transfer (neg_le_self hc.length) (Uniform.model_continuous (3/2) k _)
  let x : Trial := ⟨η,k,A,R,P,Q⟩
  have hobs := O x ⟨freq_pos L,hnear,herr,hP.solves,hQ⟩ (hη.trans (min_le_right _ _)) rfl
  refine ⟨P,hc,hw,hP,?_,incident_bounds L,?_,hobs⟩
  · have H : P (-L) = ContinuousLinearMap.id ℂ Uniform.Space := hP.solves.initial
    dsimp only [mode]
    rw [H,ContinuousLinearMap.id_apply]
    exact initial_coords L k _ hP.entry.1
  · exact hP.constrained _ (initial_admissible L k (B (-L)) hP.entry.2)

def Sufficient (L ε : ℝ) (b : ℝ → Shear.Frame) : Prop :=
  ∃ σ > 0, (∃ q, Seed (3/2) σ q) ∧
    (∀ q, Seed (3/2) σ q → ∃ A R P, Experiment L ε b q A R P) ∧
    (∀ q A, Visit (3/2) q A → budget (3/2) q ≤ σ → Clock.Evolution L A →
      ∃ R P, Experiment L ε b q A R P)

theorem sufficient (hb : Joint.Basis (3/2) b) (hε : 0 < ε)
    (hc : Cuts L) (hp : Prepared (3/2) L ε b) : Sufficient L ε b := by
  obtain ⟨δ,hδ,H⟩ := experiment_radius hb hε hc hp
  obtain ⟨s,hs,S⟩ := exists_background hb.pos hc.length hδ
  obtain ⟨r,hr,V⟩ := background_for_evolution hb.pos hc.length hδ
  have hσ := lt_min hs hr
  refine ⟨min s r,hσ,seed_exists hb.pos hσ,?_,?_⟩
  · intro q hq
    obtain ⟨A,R,h0,_,he,_,_,_,hη,hc',herr⟩ :=
      S q hq.center hq.rpos hq.apos (hq.small.trans (min_le_left _ _))
    exact ⟨A,R,H ⟨hq.center,hq.rpos,hq.apos,h0⟩ he hη hc' herr⟩
  · intro q A hv hz he
    obtain ⟨_,R,_,_,hη,hc',herr⟩ := V hv (hz.trans (min_le_right _ _)) he
    exact ⟨R,H hv he hη hc' herr⟩

theorem sufficient_eventually (hb : Joint.Basis (3/2) b) (hε : 0 < ε) :
    ∀ᶠ L in atTop, Sufficient L ε b := by
  obtain ⟨s,_,hs⟩ := prepare hb hε
  filter_upwards [eventual_cuts,eventually_ge_atTop s] with L hc hL
  exact sufficient hb hε hc (hs L hL)

end Transition.Curved
