module
public import Transition.CurvedBase
import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace Transition.Curved

/-! # Electric and magnetic matrices along the Taub locus

On an affine variation of the jet, split the diagonal entries into the
pure curvature profile, the spatial Hessian and curl, and a remainder
divisible by the square of the variation parameter. The off-diagonal
entries vanish on the background. The polynomial map on all entries
is smooth even at zero twist.
-/

theorem tidal_background (a H : ℝ) :
    tidal (backgroundJet a H) =
      ((Weyl.electric a (H^2),0),(H • Weyl.magnetic a (H^2),0)) := by
  ext <;> simp [tidal,electric,magnetic,j,lapseE,backgroundJet,
    Weyl.electric,Weyl.magnetic,Weyl.j,Weyl.b,Weyl.d] <;> ring

private theorem electric_smooth : ContDiff ℝ 1 electric := by
  unfold electric j Weyl.j lapseE
  fun_prop

private theorem magnetic_smooth : ContDiff ℝ 1 magnetic := by
  unfold magnetic j Weyl.j lapseE
  fun_prop

theorem tidal_smooth : ContDiff ℝ 1 tidal :=
  electric_smooth.prodMk magnetic_smooth

private def line (a H : ℝ) (v : Jet) (t : ℝ) := backgroundJet a H + t • v

private def defect (v : Jet) := (v.1 1 ^ 2 + v.1 2 ^ 2 + v.2.1 ^ 2)/4

private def alpha (a H : ℝ) (v : Jet) :=
  -(a*v.1 2+H*v.1 1)/2

private def errorE (a H : ℝ) (v : Jet) (t : ℝ) : Weyl.Triple :=
  let u := a + t*v.1 0
  let w := H + t*v.1 3
  let Z := v.1 2
  let Y := v.1 1
  let β := alpha u w v * (Z/2)
  (defect v - Z^2/2 - v.2.1^2/4,
   β - Weyl.b u * defect v - Y^2/4,
   -β - Weyl.d u * defect v - Y^2/4 - v.2.1^2/4)

private def errorB (a H : ℝ) (v : Jet) (t : ℝ) : Weyl.Triple :=
  let u := a + t*v.1 0
  let w := H + t*v.1 3
  let Z := v.1 2
  let Y := v.1 1
  let β := -w*defect v/2 + v.1 3*(v.2.2 1/H)/2
  (-Z*Y/2, β + (Z/2 + alpha u w v)*Y/2,
    -β + (Z/2 - alpha u w v)*Y/2)

private theorem line_electric (a H : ℝ) (v : Jet) (t : ℝ) :
    (tidal (line a H v t)).1.1 =
      Weyl.diagE (a+t*v.1 0) (H+t*v.1 3) (t*(-v.2.2 2)) + t^2 • errorE a H v t := by
  ext <;> simp [line,backgroundJet,tidal,electric,lapseE,j,Weyl.diagE,Weyl.electric,
    Weyl.j,Weyl.b,Weyl.d,Weyl.spatial,errorE,defect,alpha] <;> ring

private theorem line_magnetic (a : ℝ) {H : ℝ} (hH : H ≠ 0) (v : Jet) (t : ℝ) :
    (tidal (line a H v t)).2.1 =
      Weyl.diagB (a+t*v.1 0) (H+t*v.1 3) (t*(v.2.2 1/H)) + t^2 • errorB a H v t := by
  ext <;> simp [line,backgroundJet,tidal,magnetic,lapseE,j,Weyl.diagB,Weyl.magnetic,
    Weyl.j,Weyl.b,Weyl.d,Weyl.spatial,errorB,defect,alpha] <;> field_simp <;> ring

private theorem add_remainder {g : ℝ → Weyl.Triple} {z : Weyl.Triple}
    (hg : HasDerivAt g z 0) {r : ℝ → Weyl.Triple} (hr : DifferentiableAt ℝ r 0) :
    HasDerivAt (fun t => g t + t^2 • r t) z 0 := by
  have hs : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    exact ((hasDerivAt_id' (0:ℝ)).pow 2).congr_deriv (by norm_num)
  exact (hg.fun_add (hs.smul hr.hasDerivAt)).congr_deriv (by simp)

theorem tidal_diag (a : ℝ) {H : ℝ} (hH : H ≠ 0) (v : Jet) :
    let z := fderiv ℝ tidal (backgroundJet a H) v
    z.1.1 = Weyl.de a (H^2) (v.1 0) (v.1 3/H) (-(v.2.2 2)) ∧
    z.2.1 = H • Weyl.dm a (H^2) (v.1 0) (v.1 3/H) (v.2.2 1/H) := by
  intro z
  have id := hasDerivAt_id' (0:ℝ)
  have hl : HasDerivAt (line a H v) v 0 := by
    exact ((id.smul_const v).const_add (backgroundJet a H)).congr_deriv (by simp)
  have hz : HasDerivAt (fun t => tidal (line a H v t)) z 0 :=
    (tidal_smooth.differentiable one_ne_zero (backgroundJet a H)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hl (by simp [line])
  have ha : HasDerivAt (fun t => a+t*v.1 0) (v.1 0) 0 := by
    simpa using (id.mul_const (v.1 0)).const_add a
  have hh : HasDerivAt (fun t => H+t*v.1 3) ((H+0*v.1 3)*(v.1 3/H)) 0 := by
    simpa [mul_div_cancel₀ _ hH] using (id.mul_const (v.1 3)).const_add H
  constructor
  · have he : HasDerivAt (fun t => (tidal (line a H v t)).1.1) z.1.1 0 := hz.fst.fst
    apply he.unique
    simp_rw [line_electric]
    apply add_remainder
    · simpa using Weyl.electric_deriv ha hh (id.mul_const (-v.2.2 2))
    · unfold errorE alpha Weyl.b Weyl.d
      fun_prop
  · have hb : HasDerivAt (fun t => (tidal (line a H v t)).2.1) z.2.1 0 := hz.snd.fst
    apply hb.unique
    simp_rw [line_magnetic a hH]
    apply add_remainder
    · simpa using Weyl.magnetic_deriv ha hh (id.mul_const (v.2.2 1/H)) (by simp)
    · unfold errorB alpha
      fun_prop

end Transition.Curved

