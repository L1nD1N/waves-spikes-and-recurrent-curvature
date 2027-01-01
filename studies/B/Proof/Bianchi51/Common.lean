module
public import Bianchi32

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

open BianchiZero BianchiPast BianchiAttractor Bianchi32.Transport Bianchi32.Flight MeasureTheory
def base : Basis2 := ⟨1,0,0,1⟩

def Generic (q p : ℝ) : Prop :=
  Nonquad p ∧ ∀ g : Basis2, g.Valid → ∀ i j : Wall, i ≠ j →
    ∀ t : ℝ, coord i (g.leg q p t) = 0 → coord j (g.leg q p t) ≠ 0

def SimpleHit (i : Wall) (Y P : W) : Prop :=
  coord i P < 0 ∧ ∃ t : ℝ, 0 < t ∧ coord i (joint Y P t) = 0 ∧
    ∀ j : Wall, j ≠ i → 0 < coord j (joint Y P t)

def Realized (D : Set Vec) (Y P : W) : Prop :=
  Inside Y ∧ ∃ (d : ℕ → Data) (T : ℕ → ℝ), Tendsto T atTop atTop ∧
    AtRay d T Y P ∧ ∀ n : ℕ, ∃ x ∈ D, ∃ t : ℝ, (n:ℝ) ≤ t ∧
      ∀ s : ℝ, orbit (d n).val s = orbit x (t+s)

def flip (z : State) : State := ![z 0, z 1, z 2, -z 3, -z 4, z 5]

def WallState (i : Wall) (z : State) : Prop :=
  z ∈ space ∧ 0 ≤ z 2 ∧ z 5 = 0 ∧
    (i ≠ .frame1 → z 2 = 0) ∧ (i ≠ .frame3 → z 3 = 0) ∧ (i ≠ .curvature → z 4 = 0)

def Chord (K : Set State) (i : Wall) (P : W) : Prop :=
  ∀ r : ℝ, r ∈ Ioo (0:ℝ) 1 → ∃ z ∈ K, WallState i z ∧
    z 0 = (1-r)*X P + r*X (unitDir (reflect i P)) ∧
    z 1 = (1-r)*Z P + r*Z (unitDir (reflect i P))

def Saturation : Prop :=
  ∀ (Wn : Occ.Window univ) (N : ℕ) (K : Set State), IsClosed K → MapsTo flip K K →
    (∀ x ∈ Wn.D, ∀ t : ℝ, (N:ℝ) ≤ t → orbit x t ∈ K) → singles ⊆ K

def essential : Set State :=
  ⋂ G : Set InitialState, ⋂ (_ : volume {x : Vec | x ∈ luData ∧ stateOf x ∉ Subtype.val '' G} = 0),
    closure (limitsFrom G)

end Bianchi51
