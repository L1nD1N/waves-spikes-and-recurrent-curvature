module
public import Bianchi32.Aiming
public import Bianchi32.Segments

@[expose] public section
noncomputable section
namespace Bianchi32.Chamber
open Set Filter Transport Aim
open scoped Topology

/-- Normalize a future null vector by the height clock. -/
def unitDir (P : W) : W := mulW (height P)⁻¹ P

def Inside (Y : W) : Prop := ∀ i : Wall, 0 < coord i Y

def Regular (P : W) : Prop :=
  height P = 1 ∧ gram P P = 0 ∧ X P ≠ 0 ∧ ∀ i : Wall, coord i P ≠ 0

/-- A finite flight with ordinary hits. For initial and terminal points
inside the chamber, the open legs are interior by linear interpolation.
The affine length of each leg is exactly its increment in height. -/
inductive GoodPath : W → W → W → W → Prop
  | free {Y P : W} {t : ℝ} (reg : Regular P) (pos : 0 < t) :
      GoodPath Y P (joint Y P t) P
  | hit {Y P Z D : W} {i : Wall} {t : ℝ} (reg : Regular P) (pos : 0 < t)
      (inc : coord i P < 0) (contact : coord i (joint Y P t) = 0)
      (sep : ∀ j : Wall, j ≠ i → 0 < coord j (joint Y P t))
      (rest : GoodPath (joint Y P t) (unitDir (reflect i P)) Z D) :
      GoodPath Y P Z D

/-- A single change of angular variable and a single rescaling work
throughout an interval around the prescribed corner. -/
def Aimed (c : Center) (w Q : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ (p : ℝ → ℝ) (a b : ℝ), a < focus Q ∧ focus Q < b ∧
    ContinuousOn p (Icc a b) ∧
    (∀ x ∈ Icc a b, p x ∈ Icc (c 0-w) (c 0+w) ∧
      Inside (line (p x) (c 1) (c 2) (c 3))) ∧
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∀ x ∈ Icc a b,
      Inside (mulW C (Aim.pos Q x δ)) ∧
      GoodPath (line (p x) (c 1) (c 2) (c 3)) (wave (p x))
        (mulW C (Aim.pos Q x δ)) (unitDir (hp x 0))

end Bianchi32.Chamber
