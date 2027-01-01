module
public import Transition.JointBase
public import Transition.UniformCenter
public import Transition.Wave

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt
open scoped Matrix Real Topology

/-! Free comparison data, the two real background cuts, and the
coefficient readout. The internal wave is complex. Real inputs on the
four basis columns suffice to specify a complex-linear comparison. -/

abbrev Points := Vec ℝ × ℝ × ℝ × ℝ

def point (a : Base ℝ) : Points := (a.U, a.c, a.h, a.N)
def decode (p : Points) : Base ℝ := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
theorem decode_point (a : Base ℝ) : decode (point a) = a := rfl

def ref (m t : ℝ) : Base ℝ := ⟨Uniform.taub m t,Real.exp (-t),0,0⟩

def embed (s : State) : Vec ℂ :=
  ![s.P.val,s.P.rate,s.N,s.B]

def coefficients (m : ℝ) (b : Frame) (y : Vec ℂ) : Vec ℂ :=
  let v := (m:ℂ)*y 3-y 2
  ![(b.zero.Y.val*y 1-b.zero.Y.rate*y 0)/wr,
    (-b.zero.J.val*y 1+b.zero.J.rate*y 0)/wr,
    (-b.trans.Y.val*v+b.trans.Y.rate*y 3)/wr,
    (b.trans.J.val*v-b.trans.J.rate*y 3)/wr]

def enter (m κ : ℝ) (a : Base ℝ) (b : Frame) (u : Coeff) : Uniform.Space :=
  Uniform.pack (a.toComplex.fromCoords (freq κ) (embed (free false m (expand b u))))

/-- The extension recomputes the last two components only at high frequency.
The two extensions coincide on admissible data at any nonzero frequency. -/
def retrieve (hi : Bool) (a : Base ℝ) (κ : ℝ) (v : Uniform.Space) : Aug ℂ :=
  let x := Uniform.pack.symm v
  if hi then a.toComplex.augment (freq κ) (a.toComplex.lift (freq κ) x.1) else x

def leave (hi : Bool) (m κ : ℝ) (a : Base ℝ) (b : Frame) (v : Uniform.Space) : Vec ℂ :=
  coefficients m b (a.toComplex.coords (retrieve hi a κ v))

def send (hi : Bool) (m κ : ℝ) (a d : Base ℝ) (i o : Frame)
    (P : Uniform.Op) (u : Coeff) : Vec ℂ :=
  leave hi m κ d o (P (enter m κ a i u))

def high (κ : ℝ) : Bool := decide (1 ≤ κ)

def transfer (m κ L : ℝ) (b : ℝ → Frame) (a d : Base ℝ) (P : Uniform.Op)
    (u : Coeff) : Vec ℂ :=
  send (high κ) m κ a d (b (zin κ L)) (b (zout κ L)) P u

def change (m κ L : ℝ) (b : ℝ → Frame) (z : ℝ) : Frame :=
  Crossover.rescaled (Joint.phaseAt (zin κ L)) (κ^m) (b z)

def scaledTransfer (m κ L : ℝ) (b : ℝ → Frame) (a d : Base ℝ) (P : Uniform.Op)
    (u : Coeff) : Vec ℂ :=
  send false m κ a d (change m κ L b (zin κ L)) (change m κ L b (zout κ L)) P u

/-! Balancing large and small argument jets. Both rows of a jet are
viewed in a Euclidean chart to make continuity available at the ends. -/
abbrev Table := Vec ℝ × Vec ℝ

def table (g w : ℝ) (b : Frame) : Table :=
  (![g*w*b.zero.J.val,g*w*b.zero.Y.val,g*w*b.trans.J.val,g*w*b.trans.Y.val],
   ![w/g*b.zero.J.rate,w/g*b.zero.Y.rate,w/g*b.trans.J.rate,w/g*b.trans.Y.rate])

def frame (p : Table) : Frame :=
  ⟨⟨⟨p.1 0,p.2 0⟩,⟨p.1 1,p.2 1⟩⟩,⟨⟨p.1 2,p.2 2⟩,⟨p.1 3,p.2 3⟩⟩⟩

def zoom (κ : ℝ) : ℝ := Real.sqrt (max 1 κ)
def weight (m κ : ℝ) : ℝ := min 1 (κ^m)
def small (κ : ℝ) : ℝ := 1 / max 1 κ
def unitFreq (κ : ℝ) : ℝ := κ / max 1 κ

def profile (m κ : ℝ) (b : ℝ → Frame) (z : ℝ) : Table :=
  table (zoom κ) (weight m κ) (b z)

def normalized (m κ L : ℝ) (b : ℝ → Frame) (z : ℝ) : Table :=
  table 1 1 (change m κ L b z)

def colored (c : Coeff) : Vec ℂ := fun i => c i

theorem point_ref (m t : ℝ) :
    point (ref m t) = (Uniform.taub m t,Real.exp (-t),0,0) := rfl
theorem frame_table_one (b : Frame) : frame (table 1 1 b) = b := by
  simp [frame,table]

end Transition.Passage
