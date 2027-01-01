module
public import Bianchi51.Density

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Chamber.Basis2 Set Filter
open scoped Topology

def pivot (g : Basis2) : ℝ := (g.a:ℝ)/g.c
def tailRatio (g : Basis2) : ℝ := (g.d:ℝ)/g.c
def mesh (g : Basis2) : ℝ := 1/(g.c:ℝ)^2

structure Standard (g : Basis2) : Prop where
  det : g.a*g.d-g.b*g.c = 1
  pos : (0:ℝ) < g.c
  tail : tailRatio g ∈ Icc (0:ℝ) 1

theorem Standard.valid {g : Basis2} (h : Standard g) : g.Valid := by
  rw [Valid,h.det,one_pow]

theorem Standard.small {g : Basis2} (h : Standard g) : 0 < mesh g := by
  have := h.pos
  unfold mesh
  positivity

end Bianchi51
