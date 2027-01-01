module
public import Transition.Passage
public import Transition.WeylLocal

@[expose] public section
noncomputable section
namespace Transition.Curved
open Tilt
open scoped Real Topology

/-! # Scaled electric and magnetic matrices in areal variables

The jet consists of U, the signed twist amplitude ϑ and EU. A symmetric
three-by-three matrix is recorded as (diagonal, entries 23,31,12).
The Gauss and Codazzi polynomials use the positive sign for the second
form. All powers of the lapse cancel from the two ratios. -/

abbrev Jet := Vec ℝ × ℝ × Vec ℝ
abbrev Sym := Weyl.Triple × Weyl.Triple
abbrev Pair := Sym × Sym

def backgroundJet (a H : ℝ) : Jet := (![a-1,0,0,H],0,0)

def j (q : Jet) := Weyl.j (1+q.1 0) ((q.1 3)^2) -
  (q.1 1 ^ 2 + q.1 2 ^ 2 + q.2.1 ^ 2)/4

def lapseE (q : Jet) := -(q.1 0*q.1 2+q.1 1*q.1 3+q.1 2)/2

def electric (q : Jet) : Sym :=
  let X := q.1 0
  let Y := q.1 1
  let Z := q.1 2
  let W := q.1 3
  let v := q.2.1
  let D := q.2.2
  let u := Z/2
  let b := X/2
  let d := -1-X/2
  let α := lapseE q
  ((-2*u^2-W^2/2-j q-v^2/4,
     W^2/2-D 2/2+α*u+b*(j q+d)-Y^2/4,
    -W^2/2+D 2/2-α*u+d*(j q+b)-Y^2/4-v^2/4),
   (-D 3/2 + α*W/2-W*Z/2+j q*Y/2, -X*v/4, Y*v/4))

def magnetic (q : Jet) : Sym :=
  let X := q.1 0
  let Y := q.1 1
  let Z := q.1 2
  let W := q.1 3
  let v := q.2.1
  let D := q.2.2
  let u := Z/2
  let b := X/2
  let d := -1-X/2
  let α := lapseE q
  ((W*(b-d)/2-Z*Y/2,
    W*(j q-2*b+d)/2+(u+α)*Y/2-D 1/2,
    W*(b-j q)/2+(u-α)*Y/2+D 1/2),
   ((4*D 0 + W^2*Z + 2*W*X*Y - 2*W*Y + 3*X^2*Z + 6*X*Z +
        Y^2*Z + Z^3 + Z*v^2)/8, -W*v/4, -Z*v/4))

def tidal (q : Jet) : Pair := (electric q,magnetic q)

def inner (A B : Sym) := Weyl.dot A.1 B.1 + 2*Weyl.dot A.2 B.2
def square (A : Sym) : Sym :=
  let (a,b,c) := A.1
  let (u,v,w) := A.2
  ((a^2+v^2+w^2, b^2+w^2+u^2, c^2+u^2+v^2),
   ((b+c)*u+v*w, (a+c)*v+u*w, (a+b)*w+u*v))

def forms (p : Pair) : Weyl.Triple :=
  (8*(inner p.1 p.1 - inner p.2 p.2),16*inner p.1 p.2,
    3*inner (square p.1) p.2 - inner (square p.2) p.2)

def traces (q : Jet) : Weyl.Triple := forms (tidal q)

theorem traces_eq (q : Jet) : traces q = forms (tidal q) := rfl

/-! The real background, u derivatives and phase components of a
mode. In the variation we freeze a representative on the observation
slice before differentiating in time, as in the full linear equation. -/

def twist (a : Base ℝ) := -Real.sqrt a.N

def state (a : Base ℝ) : Jet := (a.U,twist a,(-a.e) • a.B)

def accel (a : Base ℝ) : Vec ℝ :=
  unmix a.e (Fu a.U a.N a.B + (a.M*a.N) • a.U - (a.lam*a.e) • J a.B)

def motion (a : Base ℝ) : Jet :=
  (a.B,a.M*twist a,(-a.e) • (a.lam • a.B + accel a))

def lapseD (a : Base ℝ) := a.M - 2 - a.U 0/2

def part (imag : Bool) (x : ℂ) : ℝ := if imag then x.im else x.re

def directional (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) : Vec ℂ :=
  let c := a.toComplex
  unmix c.e ((freq κ*c.c) • J v.1 + Fu c.U c.N v.1 + (c.N*v.2.1) • c.U)

def spatial (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) : Vec ℂ :=
  (freq κ*a.toComplex.c) • v.1 - a.toComplex.e • directional a κ v

def perturb (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) (imag : Bool) : Jet :=
  (fun i => part imag (v.1 i),twist a*part imag v.2.1,fun i => part imag (spatial a κ v i))

def varLapse (v : Aug ℂ) (imag : Bool) : ℝ := part imag (v.2.1 - v.2.2/2)

def slope (q d : Jet) := fderiv ℝ traces q d
def clock (q d : Jet) (l : ℝ) := (slope q d).1 / (traces q).1 - l
def rate (s : Weyl.Degree) (q d : Jet) : ℝ :=
  let u := traces q
  let v := slope q d
  Weyl.rate s u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2

def speed (a : Base ℝ) := clock (state a) (motion a) (4*lapseD a)
def Regular (a : Base ℝ) : Prop := 0 < (traces (state a)).1 ∧ 0 < speed a

def response (s : Weyl.Degree) (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) (imag : Bool) : ℝ :=
  let q := state a
  let d := perturb a κ v imag
  Weyl.project (speed a) (rate s q (motion a))
    (clock q d (4*varLapse v imag)) (rate s q d)

def contrast (s : Weyl.Degree) (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) : ℂ :=
  response s a κ v false + Complex.I * response s a κ v true

def gradient (s : Weyl.Degree) (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) : ℂ :=
  ((κ*a.c/((1-a.e^2)*speed a) : ℝ) : ℂ) * contrast s a κ v

end Transition.Curved
