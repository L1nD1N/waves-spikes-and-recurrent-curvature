module
public import Transition.CrossoverBasis
public import Mathlib.Topology.Ultrafilter

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Wall Filter
open scoped Matrix Real Topology

/-! Common definitions for simultaneous limits in wavelength and cut length.
We fix a positive order m. The two cuts use the same truncated log shift. -/

def phaseAt (x : ℝ) := phase 0 (min 1 x)

def jumpAt (m : ℝ) (b : ℝ → Frame) (x : ℝ) : Shear.Mat :=
  columns (horizon m (shift (phaseAt x) (b x).zero) (jAt m b x))

def jumpZero (m : ℝ) : Shear.Mat :=
  columns (jump (star m (leading m)) 0 (π*m*(star m (leading m))^2))

def outAt (m a : ℝ) : Shear.Mat := columns (outgoing m (leading m * a))

def scaledAt (m : ℝ) (b : ℝ → Frame) (κ L : ℝ) : Shear.Mat :=
  scaled m κ (phaseAt (zin κ L)) L L b

def law (m : ℝ) (b : ℝ → Frame) (x : ℝ) : Shear.Mat :=
  outAt m 1 * (jumpAt m b x)⁻¹

def error (m : ℝ) (b : ℝ → Frame) (κ L : ℝ) : Shear.Mat :=
  (min 1 (κ^m))^2 • (scattering m κ 0 b L L - columns (kasner m κ))

structure Basis (m : ℝ) (b : ℝ → Frame) : Prop where
  pos : 0 < m
  scalar : ScalarInputs m (leading m) b
  ode : ∀ κ, 0 < κ → ∀ t, FrameAt m (waveNumber κ) (fun s => b (waveNumber κ s)) t

theorem exists_basis {m : ℝ} (hm : 0 < m) : ∃ b, Basis m b := by
  obtain ⟨b,hb,hf⟩ := Normalization.scalar_basis hm
  exact ⟨b,hm,hb,hf⟩

theorem Basis.near {m : ℝ} {b : ℝ → Frame} (h : Basis m b) :
    ∃ B, Crossover.Near m (leading m) 0 B b :=
  near_of_basis h.pos (Normalization.leading_positive h.pos).ne' 0 h.scalar (h.ode 1 one_pos)

theorem isUnit_jumpAt (m : ℝ) (b : ℝ → Frame) (x : ℝ) : IsUnit (jumpAt m b x) :=
  columns_unit (jump_form _ _ _)

theorem isUnit_jumpZero (m : ℝ) : IsUnit (jumpZero m) :=
  columns_unit (jump_form _ _ _)

end Transition.Joint
