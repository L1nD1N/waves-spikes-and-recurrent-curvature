module
public import Bianchi32.Segments
public import Bianchi32.ChamberBase

@[expose] public section
noncomputable section
namespace Bianchi32.Co
open Transport Chamber

/-! Tangents are expressed in wall coordinates. The linear map rot is
√3 times the derivative of the angular velocity. A tangent has log
derivative U and direction derivative α rot(P). Subtracting the part
due to rotation about the backward null endpoint gives the neutral
and contracted components eta and beta. -/

def plus (Y V : W) : W := ⟨Y.m+V.m,Y.u+V.u,Y.v+V.v⟩
def minus (Y V : W) : W := ⟨Y.m-V.m,Y.u-V.u,Y.v-V.v⟩
def rot (P : W) : W := ⟨-P.m-2*P.u,2*P.m+P.u,-2*P.m⟩
def unit (P : W) := height P = 1 ∧ gram P P = 0

def J (Y P : W) := gram Y P
def back (Y P : W) := gram Y Y / (2 * J Y P)
def eta (Y P U : W) := gram U P / J Y P
def transv (Y P U : W) := (eta Y P U * gram Y (rot P) - gram U (rot P))/3
def beta (Y P U : W) (α : ℝ) :=
  (transv Y P U - back Y P * α) / J Y P

def tangent (Y P : W) (η b θ : ℝ) : W :=
  plus (plus (mulW η Y) (mulW b (rot P))) (mulW θ P)

def freeU (P U : W) (α t t' : ℝ) := plus (joint U (rot P) (t*α)) (mulW t' P)
def refP (i : Wall) (P : W) := unitDir (reflect i P)
def refA (i : Wall) (P : W) (α : ℝ) := -α / height (reflect i P)
def diffRef (i : Wall) (P V : W) :=
  mulW (height (reflect i P))⁻¹
    (minus (reflect i V) (mulW (height (reflect i V)) (refP i P)))

end Bianchi32.Co
