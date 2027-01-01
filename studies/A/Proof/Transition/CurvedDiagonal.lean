module
public import Transition.CurvedForms
public import Transition.CurvedTidal

@[expose] public section
noncomputable section
namespace Transition.Curved
open Tilt
open scoped Real Topology

/-! The derivative of the full three-dimensional contractions at a
diagonal pair sees only the diagonal variations, including the two
spatial derivative terms. -/

theorem traces_smooth : ContDiff ℝ 1 traces := forms_smooth.comp tidal_smooth

def de (a H : ℝ) (v : Jet) :=
  Weyl.de a (H^2) (v.1 0) (v.1 3/H) (-(v.2.2 2))

def dm (a H : ℝ) (v : Jet) :=
  H • Weyl.dm a (H^2) (v.1 0) (v.1 3/H) (v.2.2 1/H)

theorem traces_diag (a H : ℝ) :
    let E := Weyl.electric a (H^2)
    let B := H • Weyl.magnetic a (H^2)
    traces (backgroundJet a H) = (Weyl.K E B,Weyl.P E B,Weyl.R E B) := by
  dsimp only [traces]
  rw [tidal_background,forms_diag]

theorem slope_diag (a : ℝ) {H : ℝ} (hH : H ≠ 0) (v : Jet) :
    let E := Weyl.electric a (H^2)
    let B := H • Weyl.magnetic a (H^2)
    let u := de a H v
    let w := dm a H v
    slope (backgroundJet a H) v =
      (Weyl.K₁ E B u w,Weyl.P₁ E B u w,Weyl.R₁ E B u w) := by
  have ht := tidal_smooth.differentiable one_ne_zero (backgroundJet a H)
  have hf := forms_smooth.differentiable one_ne_zero (tidal (backgroundJet a H))
  have hd := tidal_diag a hH v
  dsimp only [slope,traces,de,dm]
  change fderiv ℝ (forms ∘ tidal) (backgroundJet a H) v = _
  rw [fderiv_comp _ hf ht,ContinuousLinearMap.comp_apply,tidal_background,forms_slope,hd.1,hd.2]

theorem clock_diag (a : ℝ) {H : ℝ} (hH : H ≠ 0) (v : Jet) (l : ℝ) :
    clock (backgroundJet a H) v l =
      Weyl.clock (Weyl.electric a (H^2)) (H • Weyl.magnetic a (H^2)) (de a H v) (dm a H v) l := by
  rw [clock,slope_diag a hH,traces_diag]
  rfl

theorem rate_diag (s : Weyl.Degree) (a : ℝ) {H : ℝ} (hH : H ≠ 0) (v : Jet) :
    rate s (backgroundJet a H) v =
      Weyl.first s (Weyl.electric a (H^2)) (H • Weyl.magnetic a (H^2)) (de a H v) (dm a H v) := by
  dsimp only [rate]
  rw [traces_diag,slope_diag a hH]
  rfl

end Transition.Curved
