module
public import Bianchi32.FreeMap
public import Bianchi32.Propagate

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport Flight
open scoped Topology

/-! A finite sequence of actual flights and passages on a regular sample.
The scale parameters are physical: L is the incoming cut, A the passive
margin, H an upper bound on the block duration, D a passage time bound,
a the forbidden angular distance and B the reciprocal velocity bound. -/

structure Scale where
  L : ℝ
  A : ℝ
  H : ℝ
  D : ℝ
  a : ℝ
  B : ℝ
  cut : 20 ≤ L
  horizon : A ≤ 48*H
  duration : 0 ≤ D
  margin : 1000*(1+D+L) ≤ A
  angle : 0 < a
  inverse : 10 ≤ B
  transverse : 100 ≤ B*a
  small : 100*B*rapid (L/2) (2*H+2) ≤ 1

def Scale.radius (p : Scale) := p.A/(10^6*p.B^2*(p.H+2))

/-- The good event only tests actual contacts, without specifying the
number, times or order of those contacts. -/
structure Contact (p : Scale) (q : State) (i : Wall) : Prop where
  far : ∀ j, j ≠ i → p.A ≤ coord j (walls q)
  speed : p.a ≤ |coord i (vel q)|
  first : p.a ≤ |q 0|
  regular : p.a ≤ |q 0 + 8/5|

def Tested (p : Scale) (d : Data) (t : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, Above p.L (walls (orbit d.val s)) → ∀ i,
    coord i (walls (orbit d.val s)) = p.L → Contact p (orbit d.val s) i

structure Sample (p : Scale) (d : Data) (t : ℝ) : Prop where
  length : p.A ≤ 48*t
  upper : t ≤ p.H
  start : Above p.A (walls (orbit d.val 0))
  stop : Above p.A (walls (orbit d.val t))
  tested : Tested p d t

structure Entry (p : Scale) (d : Data) (i : Wall) : Prop where
  cut : coord i (walls (orbit d.val 0)) = p.L
  far : ∀ j, j ≠ i → p.A ≤ coord j (walls (orbit d.val 0))
  incident : coord i (vel (orbit d.val 0)) ≤ -p.a
  first : p.a ≤ |orbit d.val 0 0|
  regular : p.a ≤ |orbit d.val 0 0 + 8/5|

structure Exit (p : Scale) (d : Data) (i : Wall) (t : ℝ) : Prop where
  duration : t ∈ Icc 0 p.D
  clear : p.L ≤ coord i (walls (orbit d.val t))
  outgoing : 1 ≤ p.B * coord i (vel (orbit d.val t))

/-- The extra predicate P can retain any further information or variation
bounds supplied by the single-passage construction. -/
def Passages (p : Scale) (P : Wall → Data → ℝ → Prop) : Prop :=
  ∀ (i : Wall) (d : Data), Entry p d i → ∃ t, Exit p d i t ∧ P i d t

/-- The permitted neighborhood uses normalized positions and unscaled
velocities. Its intersection with the initial cut is allowed. -/
structure Near (p : Scale) (e d : Data) : Prop where
  clear : Above p.L (walls (orbit e.val 0))
  pos : ∀ i, |coord i (walls (orbit e.val 0)) - coord i (walls (orbit d.val 0))| ≤ p.H*p.radius
  dir : ∀ i, |coord i (vel (orbit e.val 0)) - coord i (vel (orbit d.val 0))| ≤ p.radius

structure Stable (p : Scale) (e : Data) (a : Face) (c s : ℝ) : Prop where
  close : |a.ideal e c - s| ≤ p.A/1000
  windows : ∀ M ∈ Icc (a.ideal e c + 1/2) (a.ideal e c + 1),
    Window e a c (p.L/2) M p.B

structure Gap (p : Scale) (d : Data) (a : Face) (c s : ℝ) : Prop where
  length : p.A ≤ 48*s
  upper : s ≤ p.H
  clear : Within d p.L s
  hit : a.level d s = c
  window : Window d a c (p.L/2) (s+1) p.B
  exact_time : window.time = s
  stable : ∀ e : Data, Near p e d → Stable p e a c s

inductive Chain (p : Scale) (h : ℝ) (P : Wall → Data → ℝ → Prop) : Data → ℝ → ℕ → Prop
  | finish {d : Data} {t : ℝ} (last : Gap p d .horizontal h t) : Chain p h P d t 0
  | bounce {d : Data} {s t u : ℝ} {i : Wall} {k : ℕ}
      (gap : Gap p d (.incoming i) (-p.L) s)
      (enter : Entry p (advance d s) i)
      (leave : Exit p (advance d s) i t)
      (passage : P i (advance d s) t)
      (tail : Chain p h P (advance (advance d s) t) u k) :
      Chain p h P d (s+t+u) (k+1)

namespace Scale

variable (p : Scale)

theorem cut_pos : 0 < p.L := by linarith [p.cut]
theorem margin_pos : 0 < p.A := by linarith [p.cut,p.duration,p.margin]
theorem inv_pos : 0 < p.B := by linarith [p.inverse]
theorem H_pos : 0 < p.H := by linarith [p.horizon,p.margin_pos]
theorem radius_pos : 0 < p.radius := by
  have := p.inv_pos
  have := p.H_pos
  have := p.margin_pos
  unfold radius
  positivity

end Scale
end Bianchi32.Free
