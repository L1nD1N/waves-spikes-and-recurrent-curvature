module
public import Repeated.Sharp
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section
noncomputable section
namespace Repeated

/-! A real observation of one incident wave at a specified point. -/
abbrev RWave := Fin 4 → ℝ
abbrev RMat := Matrix (Fin 4) (Fin 4) ℝ

def point (P : Mat) (v : Wave) : RWave := fun i => (P.mulVec v i).re

def realBlock (P : Mat) (d : Wave) : RMat := Matrix.of fun i j => (P i j * d j).re

def realParam (d : Wave) (z : RWave × RWave) : Wave :=
  fun i => d i * ((z.1 i : ℂ) + (z.2 i : ℂ) * Complex.I)

end Repeated
