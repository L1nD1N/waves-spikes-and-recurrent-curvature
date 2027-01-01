module
public import Bianchi32.FreeUnitLip

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Sector)
open scoped Topology

/-! Tangents of the exact unit direction. The two planar coordinates of
a unit null velocity satisfy m²+mu+u²=9. Their linearized equation fixes
the direction derivative as a multiple of the coframe rotation. -/

variable {f : ℝ → Data} {x L : ℝ}

theorem unitVel_smooth {q : State} (hq : Sector q) (hr : Radii L q) (i : Wall) :
    ContDiffAt ℝ 1 (fun z : State => coord i (unitVel z)) q := by
  have hb : ContDiff ℝ 1 Bsq := by unfold Bsq; fun_prop
  have he : ContDiffAt ℝ 1 ee q := by
    unfold ee
    exact (show ContDiffAt ℝ 1 (fun z : State => z 5^2) q by fun_prop).div hb.contDiffAt
      (Bsq_pos hq.2.1).ne'
  have hu : 0 < 1-q 2^2-Bsq q := Real.sqrt_pos.mp hr.rad_pos
  have hv : 0 < 1-ee q := Real.sqrt_pos.mp hr.chi_pos
  have hr' : ContDiffAt ℝ 1 rad q := by
    exact (show ContDiffAt ℝ 1 (fun z : State => 1-z 2^2-Bsq z) q by fun_prop).sqrt hu.ne'
  have hc' : ContDiffAt ℝ 1 chi q := (contDiffAt_const.sub he).sqrt hv.ne'
  have hz : ContDiff ℝ 1 zz := by unfold zz; fun_prop
  have hp := hr.rad_pos
  have hc := hr.chi_pos
  cases i <;> simp only [unitVel,coord,ray] <;> fun_prop (disch := positivity)

theorem unitVelocity_smooth (hL : 10 ≤ L)
    (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hu : Above L (walls (orbit (f x).val 0))) (i : Wall) :
    ContDiffAt ℝ 1 (unitVelocity f i) x := by
  have h := unitVel_smooth (sector (f x) 0) (radii (by linarith : 9 ≤ L) (sector (f x) 0) hu) i
  have hd : ContDiffAt ℝ 1 (fun y => orbit (f y).val 0) x :=
    contDiff_orbit_joint.contDiffAt.comp (f := fun y => ((f y).val,(0:ℝ))) x
      (hf.prodMk contDiffAt_const)
  exact h.comp (f := fun y => orbit (f y).val 0) x hd

theorem near_above (hf : ContDiffAt ℝ 1 (fun y => (f y).val) x)
    (hu : Above L (walls (orbit (f x).val 0))) :
    ∀ᶠ y in 𝓝 x, Above (L-1) (walls (orbit (f y).val 0)) := by
  have h (i : Wall) : ∀ᶠ y in 𝓝 x, L-1 ≤ coord i (walls (orbit (f y).val 0)) :=
    (position_smooth hf (τ := 0) contDiffAt_const i).continuousAt
      (le_mem_nhds (show L-1 < position f 0 i x from lt_of_lt_of_le (by linarith) (hu i)))
  filter_upwards [h .frame1,h .frame3,h .curvature] with y h1 h2 h3 i
  cases i <;> assumption

theorem unit_quad {P : W} (h : Co.unit P) : P.m^2+P.m*P.u+P.u^2 = 9 := by
  have h' := h.2
  rw [gram,h.1] at h'
  unfold X Z at h'
  linarith only [h']

theorem alpha_algebra {P U : W} (hp : Co.unit P)
    (hu : height U = 0)
    (horth : (2*P.m+P.u)*U.m + (P.m+2*P.u)*U.u = 0) (i : Wall) :
    coord i U = (-gram U (Co.rot P)/3) * coord i (Co.rot P) := by
  let a := (P.m*U.u-P.u*U.m)/18
  have ha : -gram U (Co.rot P)/3 = a := by
    rw [gram,hu]
    unfold a
    simp only [X,Z,Co.rot]
    ring
  have hq := unit_quad hp
  have hm : U.m = a * (-P.m-2*P.u) := by
    unfold a
    linear_combination -U.m/9*hq + P.m/18*horth
  have h2 : U.u = a * (2*P.m+P.u) := by
    unfold a
    linear_combination -U.u/9*hq + P.u/18*horth
  rw [ha]
  cases i
  · exact hm
  · exact h2
  · simp only [coord,Co.rot]
    unfold height at hu
    linarith only [hu,hm,h2]

end Bianchi32.Free
