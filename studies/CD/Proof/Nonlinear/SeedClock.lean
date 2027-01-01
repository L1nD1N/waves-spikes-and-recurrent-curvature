module

public import Nonlinear.Potential
public import Nonlinear.Ehlers
public import Repeated.Jets
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! The areal chart of an exceptional VI orbit. The coordinate `s-θ` has
strictly positive derivative in past Hubble time. We invert it on its open
range only, without assuming that either end of the range is infinite. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter
open scoped Topology

variable (x : Bianchi32.Data)

def seedVI (t : ℝ) : VI := Repeated.vi (orbit x t)

theorem seedInterior (t : ℝ) : Repeated.Interior (seedVI x t) :=
  Repeated.interior x.property t

def seedPace (t : ℝ) : ℝ := Repeated.pace (seedVI x t)

def seedDrift (t : ℝ) : ℝ := (seedVI x t).a ^ 2 / (seedVI x t).d

def seedClock (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, seedPace x u

def seedPhase (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, seedDrift x u

@[simp] theorem seedClock_zero : seedClock x 0 = 0 := by simp [seedClock]

@[simp] theorem seedPhase_zero : seedPhase x 0 = 0 := by simp [seedPhase]

theorem seedPace_pos (t : ℝ) : 0 < seedPace x t :=
  div_pos (seedInterior x t).delta (seedInterior x t).d

theorem seedPace_continuous : Continuous (seedPace x) :=
  continuous_iff_continuousAt.mpr fun t =>
    (Repeated.delta_deriv (x := x.val) t).continuousAt.div
      (Repeated.d_deriv t).continuousAt (seedInterior x t).d.ne'

theorem seedDrift_continuous : Continuous (seedDrift x) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((Repeated.a_deriv (x := x.val) t).pow 2).continuousAt.div
      (Repeated.d_deriv t).continuousAt (seedInterior x t).d.ne'

theorem seedClock_deriv (t : ℝ) :
    HasStrictDerivAt (seedClock x) (seedPace x t) t :=
  (seedPace_continuous x).integral_hasStrictDerivAt 0 t

theorem seedPhase_deriv (t : ℝ) :
    HasDerivAt (seedPhase x) (seedDrift x t) t :=
  ((seedDrift_continuous x).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem seedClock_mono : StrictMono (seedClock x) := by
  refine strictMono_of_deriv_pos fun t => ?_
  rw [(seedClock_deriv x t).hasDerivAt.deriv]
  exact seedPace_pos x t

def seedTime : ℝ → ℝ := Function.invFun (seedClock x)

@[simp] theorem seedTime_clock (t : ℝ) : seedTime x (seedClock x t) = t :=
  Function.leftInverse_invFun (seedClock_mono x).injective t

theorem seedTime_deriv (t : ℝ) :
    HasDerivAt (seedTime x) (seedPace x t)⁻¹ (seedClock x t) :=
  ((seedClock_deriv x t).to_local_left_inverse (seedPace_pos x t).ne'
    (Eventually.of_forall (seedTime_clock x))).hasDerivAt

/-- Areal coordinates (s,θ) as functions of (τ,θ). -/
def seedPoint (t θ : ℝ) : Ehlers.Domain := (seedClock x t + θ, θ)

def seedStrip : Set Ehlers.Domain := {p | p.1 - p.2 ∈ Set.range (seedClock x)}

theorem seedStrip_open : IsOpen (seedStrip x) :=
  (isOpenMap_of_hasStrictDerivAt (seedClock_deriv x)
    (fun t => (seedPace_pos x t).ne')).isOpen_range.preimage
      (continuous_fst.sub continuous_snd)

@[simp] theorem seedPoint_mem (t θ : ℝ) : seedPoint x t θ ∈ seedStrip x :=
  ⟨t, (add_sub_cancel_right _ _).symm⟩

theorem seedStrip_param {p : Ehlers.Domain} (hp : p ∈ seedStrip x) :
    ∃ t θ : ℝ, p = seedPoint x t θ := by
  obtain ⟨t,ht⟩ := hp
  exact ⟨t,p.2, Prod.ext (by simp [seedPoint, ht]) rfl⟩

end Nonlinear
