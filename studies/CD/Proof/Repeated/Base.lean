module
public import Transition.TiltBackground
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt

abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
abbrev Wave := Fin 4 → ℂ

def generator (a : Base ℂ) (w : ℂ) : Mat :=
  Matrix.of fun i j => (a.reduced w (Pi.single j 1)) i +
    (w*a.e^2/(1-a.e^2)) * ((Pi.single j 1 : Wave) i)

def rate (a : Base ℂ) := 4 + a.U 0 - 2*a.M

def outputs (a : Base ℂ) (w : ℂ) (f : Wave) : Wave :=
  let b := a.read w f
  let p := (f 2 + a.e*f 0)/(w*a.c)
  let T := (p-2*b)/rate a
  ![f 0 - a.B 0*T, f 3 - a.B 3*T, b-a.M*T, -(w+a.lam)*T]

def observation (a : Base ℂ) (w : ℂ) : Mat :=
  Matrix.of fun i j => outputs a w (Pi.single j 1) i

end Repeated

