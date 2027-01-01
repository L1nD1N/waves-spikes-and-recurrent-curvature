module
public import Nonlinear.Dynamics
public import Nonlinear.TidalBase
public import Nonlinear.WedgeValues

@[expose] public section
noncomputable section
namespace Nonlinear
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
open Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
open Set Filter MeasureTheory
open scoped Topology

open Transition Transition.Curved Ehlers

/-! Quadratic Weyl traces in the area-normalized tetrad.
The signs survive multiplication by the fourth power of the lapse. -/

def invariants (x : Bianchi32.Data) (ε t ξ : ℝ) :=
  Wedge.scalars (transformedJet x ε t ξ)

theorem identity_jet (q : State) :
    limitJet q 1 = ((Repeated.vi q).U,0,0) := by
  have he (u : Transition.Tilt.Vec ℝ) : Ehlers.spin 1 u = u := by
    funext i
    fin_cases i <;> simp [Ehlers.spin,Ehlers.T,Ehlers.V]
  have hs (u : Transition.Tilt.Vec ℝ) :
      spinRate 1 (Ehlers.T u) u 0 = 0 := by
    funext i
    fin_cases i <;> simp [spinRate,turn,Ehlers.spin,Ehlers.T,Ehlers.V]
  rw [limitJet,he,hs]

theorem invariant_return {q : State}
    (h : q = Repeated.visitCenter ∨ q = Bianchi51.flip Repeated.visitCenter) :
    (Wedge.scalars (limitJet q 1)).1 = -441/256 := by
  rw [identity_jet]
  rcases h with rfl | rfl
  · have he : (Repeated.vi Repeated.visitCenter).U = ![0,0,0,3/2] := by
      funext i
      fin_cases i <;> norm_num [Repeated.vi,Repeated.visitCenter,Tilt.VI.U,Tilt.VI.num,
        Tilt.VI.delta,Tilt.VI.rho]
      linear_combination Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) / 2
    rw [he]
    exact congrArg Prod.fst Wedge.center_positive.background
  · have he : (Repeated.vi (Bianchi51.flip Repeated.visitCenter)).U = ![0,0,0,-3/2] := by
      funext i
      fin_cases i <;> norm_num [Repeated.vi,Repeated.visitCenter,Bianchi51.flip,Tilt.VI.U,
        Tilt.VI.num,Tilt.VI.delta,Tilt.VI.rho]
      linear_combination -Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3) / 2
    rw [he]
    exact congrArg Prod.fst Wedge.center_negative.background

theorem invariant_kasner :
    Wedge.scalars (limitJet Trap.sharp 1) = (9312 + 5376*Real.sqrt 3, 0) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hn : 2 - Real.sqrt 3 ≠ 0 := by intro hh; nlinarith
  have he : (Repeated.vi Trap.sharp).U = ![Wedge.kasnerX,0,0,0] := by
    funext i
    fin_cases i <;> norm_num [Repeated.vi,Trap.sharp,Tilt.VI.U,Tilt.VI.num,Tilt.VI.delta,
      Tilt.VI.rho,Wedge.kasnerX]
    field_simp
    nlinarith
  rw [identity_jet,he]
  exact Wedge.kasner.background

/-- Write the two currents of a centered frame transition with real
coefficient y. Only the identity y² = 3 is used in their contractions. -/
def sideModel (y : ℝ) (h : ℂ) : Transition.Curved.Jet :=
  let u := ![-1,y,0,0]
  (Ehlers.spin h u,0,Ehlers.spinRate h (Ehlers.T u) u 0)

theorem at_frame (b : ℝ) (h : ℂ) :
    limitJet (frameCenter b) h = sideModel (Real.sqrt 3*b) h := by
  have he : (Repeated.vi (frameCenter b)).U = ![-1,Real.sqrt 3*b,0,0] := by
    funext i
    fin_cases i <;> norm_num [Repeated.vi,frameCenter,Tilt.VI.U,Tilt.VI.num,Tilt.VI.delta,Tilt.VI.rho]
    ring
  simp only [limitJet,sideModel,he]

private theorem u_center (y : ℝ) (h : y^2 = 3) :
    sideModel y (-1) = (![1,-y,0,0],0,![0,0,-6,-2*y]) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  all_goals
    funext i
    fin_cases i <;> simp [sideModel,Ehlers.spinRate,Ehlers.turn,Ehlers.spin,Ehlers.T,Ehlers.V]
    all_goals nlinarith

private theorem u_right (y : ℝ) (h : y^2 = 3) :
    sideModel y (-Complex.I) = (![0,0,-y,-1],0,![-y,3,0,0]) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  all_goals
    funext i
    fin_cases i <;> simp [sideModel,Ehlers.spinRate,Ehlers.turn,Ehlers.spin,Ehlers.T,Ehlers.V]
  nlinarith

private theorem u_left (y : ℝ) (h : y^2 = 3) :
    sideModel y Complex.I = (![0,0,y,1],0,![y,-3,0,0]) := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  all_goals
    funext i
    fin_cases i <;> simp [sideModel,Ehlers.spinRate,Ehlers.turn,Ehlers.spin,Ehlers.T,Ehlers.V]
  nlinarith


set_option maxHeartbeats 650000 in
/-- The central sign of the physical Kretschmann scalar differs from
both flanks. Spatial orientation fixes the signs of the dual invariant. -/
theorem frame_colors {b : ℝ} (hb : b = 1 ∨ b = -1) :
    Wedge.scalars (limitJet (frameCenter b) (-1)) = (210,0) ∧
    Wedge.scalars (limitJet (frameCenter b) Complex.I) = (-12,-102) ∧
    Wedge.scalars (limitJet (frameCenter b) (-Complex.I)) = (-12,102) := by
  have hh : (Real.sqrt 3*b)^2 = 3 := by
    rcases hb with rfl | rfl <;> norm_num [Real.sq_sqrt]
  rw [at_frame,at_frame,at_frame,u_center _ hh,u_left _ hh,u_right _ hh]
  generalize Real.sqrt 3*b = y at *
  have hc : y^3 = 3*y := by linear_combination y*hh
  have hd : y^4 = 9 := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul,hh]; norm_num
  have hf : y^6 = 27 := by rw [show (6:ℕ) = 2*3 from rfl, pow_mul,hh]; norm_num
  refine ⟨?_,?_,?_⟩
  all_goals
    simp [Wedge.scalars,traces,forms,tidal,Curved.inner,Weyl.dot,Curved.electric,
      Curved.magnetic,Curved.j,Weyl.j,lapseE,hh,hc]
    try constructor
  all_goals ring_nf
  all_goals norm_num [hh,hc,hd,hf]

end Nonlinear
