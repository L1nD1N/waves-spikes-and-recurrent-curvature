module
public import Transition.RadiationChange
public import Transition.RadiationEnergy

@[expose] public section
noncomputable section
namespace Transition.Radiation
open Real

/-! Assemble the four large-z bounds, small-z limits and time ODEs
without any assumption of an oscillatory phase expansion. -/

variable {m C t₀ : ℝ} {b : ℝ → Shear.Frame}

theorem inputs (hb : ∀ t, Wall.FrameAt m (fun s => exp (-s)) b t) (hw : (b t₀).valid)
    (hj : Shear.SmallZero (fun z => (b (-log z)).zero.J) 0)
    (hy : Shear.SmallZero (fun z => (b (-log z)).zero.Y) Shear.wr)
    (hJ : Shear.SmallTrans m (fun z => (b (-log z)).trans.J) 0)
    (hY : Shear.SmallTrans m (fun z => (b (-log z)).trans.Y) (-C)) :
    Shear.ScalarInputs m C (freqFrame b) :=
  ⟨fun z _ => Wall.frame_valid hb hw (-log z),
   oscillatory_zero (fun t => (hb t).zeroJ),oscillatory_zero (fun t => (hb t).zeroY),
   oscillatory (fun t => (hb t).transJ),oscillatory (fun t => (hb t).transY),hj,hy,hJ,hY⟩

/-- One basis serves for all positive scales κ. The two Wronskians may
be fixed at different reference times. -/
theorem assemble {j y J Y : ℝ → Shear.Jet} {t₁ : ℝ}
    (dj : ∀ t, Wall.JetAt (-(exp (-t))^2) j t)
    (dy : ∀ t, Wall.JetAt (-(exp (-t))^2) y t)
    (dJ : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) J t)
    (dY : ∀ t, Wall.JetAt (m^2 - exp (-t)^2) Y t)
    (w₀ : Shear.bracket (j t₀) (y t₀) = Shear.wr)
    (w₁ : Shear.bracket (J t₁) (Y t₁) = Shear.wr)
    (hj : Shear.SmallZero (fun z => j (-log z)) 0)
    (hy : Shear.SmallZero (fun z => y (-log z)) Shear.wr)
    (hJ : Shear.SmallTrans m (fun z => J (-log z)) 0)
    (hY : Shear.SmallTrans m (fun z => Y (-log z)) (-C)) :
    ∃ B : ℝ → Shear.Frame, Shear.ScalarInputs m C B ∧
      ∀ κ, 0 < κ → ∀ t, Wall.FrameAt m (Wall.waveNumber κ)
        (fun s => B (Wall.waveNumber κ s)) t := by
  let g := fun t => (⟨⟨j t,y t⟩,⟨J t,Y t⟩⟩ : Shear.Frame)
  have hg (t : ℝ) : Wall.FrameAt m (fun s => exp (-s)) g t := ⟨dj t,dy t,dJ t,dY t⟩
  have hw : (g t₀).valid := ⟨w₀,(bracket_const dJ dY t₀ t₁).trans w₁⟩
  exact ⟨freqFrame g, inputs hg hw hj hy hJ hY, fun _ hk => frame hk hg⟩

end Transition.Radiation
