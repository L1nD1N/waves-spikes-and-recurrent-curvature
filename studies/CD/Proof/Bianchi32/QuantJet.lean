module
public import Bianchi32.QuantPlan
public import Bianchi32.FreeUnit

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! The jet of a curve is evaluated in the original coordinates and
uses the exact unit direction. There is no choice of angular lift at
an intermediate wall. -/

structure Jet where
  Y : W
  P : W
  U : W
  a : ℝ

def Jet.V (e : Jet) := mulW e.a (rot e.P)
def Jet.j (e : Jet) := J e.Y e.P
def Jet.u (e : Jet) := eta e.Y e.P e.U
def Jet.v (e : Jet) := beta e.Y e.P e.U e.a
def Jet.b (e : Jet) := max |e.u| |e.v|
def Jet.flight (e : Jet) (t r : ℝ) : Jet :=
  ⟨joint e.Y e.P t,e.P,freeU e.P e.U e.a t r,e.a⟩
def Jet.bounce (e : Jet) (i : Wall) : Jet :=
  ⟨reflect i e.Y,refP i e.P,reflect i e.U,refA i e.P e.a⟩

def jet (f : ℝ → Data) (x : ℝ) : Jet :=
  ⟨walls (orbit (f x).val 0),Free.unitVel (orbit (f x).val 0),
    ⟨deriv (Free.position f 0 .frame1) x,deriv (Free.position f 0 .frame3) x,
     deriv (Free.position f 0 .curvature) x⟩,Free.alpha f x⟩

theorem jet_pos (f : ℝ → Data) (x : ℝ) (i : Wall) :
    coord i (jet f x).U = deriv (Free.position f 0 i) x := by cases i <;> rfl

def limW (Y : W) (b : ℝ) : Prop := ∀ i, |coord i Y| ≤ b

structure Approx (p : Plan) (A : ℝ) (e m : Jet) : Prop where
  pos : ∀ i, |coord i e.Y - coord i m.Y| ≤ p.w^400
  dir : ∀ i, |coord i e.P - coord i m.P| ≤ p.w^400 / p.T
  vec : ∀ i, |coord i e.U - coord i m.U| ≤ p.w^400 * A
  ang : ∀ i, |coord i e.V - coord i m.V| ≤ p.w^400 / p.T * A

def shift (f : ℝ → Data) (τ : ℝ → ℝ) (x : ℝ) := advance (f x) (τ x)

def Smooth (f : ℝ → Data) (x : ℝ) := ContDiffAt ℝ 1 (fun y => (f y).val) x

end Bianchi32.Quant

