module
public import Bianchi32.OccGrid
public import Bianchi32.OccCuspAngle

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

/-- Both pairs under study involve the first wall. The remaining pair
is excluded almost everywhere by the earlier boundary theorem. -/
def pair (B : ℝ) (q : State) : Prop :=
  mm q ≤ B ∧ (uu q ≤ B ∨ vv q ≤ B)

def band (B R : ℝ) : Set Vec :=
  {x | x ∈ positiveData ∧ pair B (stateOf x) ∧ 1 + I (stateOf x) ≤ R}

def price (B : ℝ) := 32 * √3 * π * B * (B+1)

lemma band_bound {B R : ℝ} (hb : 1 ≤ B) (hr : 1 ≤ R) :
    μ (band B R) ≤ ENNReal.ofReal (price B * R) := by
  let U := {x ∈ band B R | uu (stateOf x) ≤ B}
  let V := {x ∈ band B R | vv (stateOf x) ≤ B}
  have sub : band B R ⊆ U ∪ V := by
    intro x h
    exact h.2.1.2.imp (fun a => ⟨h,a⟩) (fun a => ⟨h,a⟩)
  have aux (x) (hx : x ∈ band B R) : uu (stateOf x) ≤ 3*R ∧ |yy (stateOf x)| ≤ 4*R := by
    have hs := sector hx.1 0
    rw [orbit_zero] at hs
    have hl := (cusp_components hs).1
    obtain ⟨_,hu,hv⟩ := walls_nonneg hs.1 hs.2.2 hs.2.1
    have hy := y_abs hs.2.1
    unfold vv at hv hy
    constructor <;> linarith [hx.2.2]
  have hB : 0 ≤ B := by linarith
  have hR : 0 ≤ R := by linarith
  have hU := box (A := U) hB hB (show 0 ≤ 4*R by positivity) Real.pi_pos.le
    (fun x h => ⟨h.1.1,h.1.2.1.1,h.2,(aux x h.1).2,angle_bound _⟩)
  have hV := box (A := V) hB (show 0 ≤ 3*R by positivity) (show 0 ≤ B+1 by positivity)
    Real.pi_pos.le (fun x h => by
      have hs := sector h.1.1 0
      rw [orbit_zero] at hs
      exact ⟨h.1.1,h.1.2.1.1,(aux x h.1).1,(y_abs hs.2.1).trans
        (add_le_add_left h.2 _),angle_bound _⟩)
  refine (measure_mono sub).trans ((measure_union_le U V).trans ((add_le_add hU hV).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold price
  linarith only [show 0 ≤ √3 * π * B * R by positivity, show 0 ≤ √3 * π * B^2 * R by positivity]

end Bianchi32.Occ
