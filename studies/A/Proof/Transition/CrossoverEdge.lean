module
public import Transition.CrossoverBase

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! Exact endpoint formulas (6) and (8) with χ = 0.
The reduced expression also holds at h=0, without dividing by h.
This lets us evaluate it directly at a degenerate limiting frame. -/

def offset (out : Bool) (m h : ℝ) (U W : Jet) :=
  W.rate + 2*m*h^2*d h*(U.val + sign out*W.val)

def crossU (out : Bool) (m h : ℝ) (U W f : Jet) :=
  f.val*offset out m h U W - f.rate*W.val

def crossV (m : ℝ) (U W f : Jet) :=
  f.val*(U.rate+m*W.val) - f.rate*U.val

def edge (out : Bool) (m h : ℝ) (p q : Pair) (c : Coeff) : Coeff :=
  let U := p.eval (c 0) (c 1)
  let W := q.eval (c 2) (c 3)
  let D := sign out * π * d h
  ![th h*c 0 + D*crossU out m h U W p.Y,
    th h*c 1 - D*crossU out m h U W p.J,
    th h*c 2 - D*crossV m U W q.Y,
    th h*c 3 + D*crossV m U W q.J]

lemma longitudinal (out : Bool) (m h : ℝ) (s : Seed) (f : Jet) :
    bracket f (raw out m 0 h s).U = th h*bracket f s.U +
      2*sign out*d h*crossU out m h s.U (oriented out m h s.V) f := by
  cases out <;> simp [bracket,raw,project,wall,signedT,sign,oriented,crossU,offset,sh,th_add] <;> ring

lemma transverse (out : Bool) (m h : ℝ) (s : Seed) (f : Jet) :
    bracket f (raw out m 0 h s).V = th h*bracket f s.V -
      2*sign out*d h*crossV m s.U (oriented out m h s.V) (oriented out m h f) := by
  cases out <;> simp [bracket,raw,project,wall,signedT,sign,oriented,crossV,scale,sh,th_add] <;> ring

variable {b : Frame} {η q : ℝ}

/-- The exact endpoint in variables that stay regular as h → 0. -/
theorem endpoint_edge (out : Bool) (m h : ℝ) (hb : b.valid) (c : Coeff) :
    endpoint out m 0 h b c = edge out m h b.zero (window out m h b.trans) c := by
  have hp := Real.pi_pos
  ext i
  fin_cases i <;>
    simp [endpoint,Shear.read,longitudinal,transverse,edge,expand,
      left _ hb.1,right _ hb.1,left _ hb.2,right _ hb.2,window_eval] <;>
    simp only [window,wr] <;> field_simp <;> ring

theorem conjugate_in (m h ℓ : ℝ) (hb : b.valid) (hη : η ≠ 0) (hq : q ≠ 0)
    (he : η = q*h) (c : Coeff) :
    conjugate false m h ℓ η b c =
      edge false m h (shift ℓ b.zero)
        (inPair m h (regular m q b.trans) (singular m q b.trans)) c := by
  rw [conjugate_eq,endpoint_edge _ _ _ (rescaled_valid hb ℓ hη),window_in m h ℓ b hη hq he]
  rfl

theorem conjugate_out (m h ℓ : ℝ) (hb : b.valid) (hη : η ≠ 0) (hq : q ≠ 0)
    (he : q = η*h) (c : Coeff) :
    conjugate true m h ℓ η b c =
      edge true m h (shift ℓ b.zero)
        (outPair m h (regular m q b.trans) (singular m q b.trans)) c := by
  rw [conjugate_eq,endpoint_edge _ _ _ (rescaled_valid hb ℓ hη),window_out m h ℓ b hη hq he]
  rfl

/-- Physical p at the cut for the normalized input c. -/
def position (out : Bool) (m h ℓ η : ℝ) (b : Frame) (c : Coeff) :=
  (wall m (signedT out h) (sh h) 1 (expand b (restore ℓ η c))).P.val

lemma position_window (out : Bool) (m h ℓ η : ℝ) (b : Frame) (c : Coeff) :
    let U := (shift ℓ b.zero).eval (c 0) (c 1)
    let W := (window out m h (rescaled ℓ η b).trans).eval (c 2) (c 3)
    position out m h ℓ η b c + sign out*U.val =
      2*d h*(sign out*h^2*U.val-W.val) := by
  simp only [position,←expand_rescaled,window_eval]
  simp only [wall,expand,oriented]
  cases out <;> simp [sign,signedT,th_add,sh,rescaled] <;> ring

/-- Outgoing identity (6), q = z₊^m = η h and r = h². -/
theorem eq6 (m h ℓ : ℝ) (hb : b.valid) (hη : η ≠ 0) (hq : q ≠ 0)
    (he : q = η*h) (c : Coeff) :
    let U := (shift ℓ b.zero).eval (c 0) (c 1)
    let j := regular m q b.trans
    let y := singular m q b.trans
    let W := h^2*j.val*c 2 + y.val*c 3
    let t := conjugate true m h ℓ η b c
    position true m h ℓ η b c + U.val = 2*d h*(h^2*U.val-W) ∧
    t 2 - c 2 = -π*d h*(y.val*U.rate-y.rate*U.val+m*y.val*W)-2*d h*h^2*c 2 ∧
    t 3 - c 3 = π*d h*h^2*(j.val*U.rate+(2*m*j.val-j.rate)*U.val+m*j.val*W)-
      2*d h*h^2*c 3 := by
  dsimp only
  constructor
  · have hp := position_window true m h ℓ η b c
    simp only [window_out m h ℓ b hη hq he,sign,ite_true,one_mul] at hp
    rw [hp]
    simp only [outPair,Pair.eval]
    ring
  · rw [conjugate_out m h ℓ hb hη hq he]
    constructor <;> simp [edge,sign,crossV,outPair,Pair.eval,th_add] <;> ring

/-- Incoming identity (8), η = x^m h = q h and r = h². -/
theorem eq8 (m h ℓ : ℝ) (hb : b.valid) (hη : η ≠ 0) (hq : q ≠ 0)
    (he : η = q*h) (c : Coeff) :
    let U := (shift ℓ b.zero).eval (c 0) (c 1)
    let j := regular m q b.trans
    let y := singular m q b.trans
    let W := j.val*c 2 + h^2*y.val*c 3
    let t := conjugate false m h ℓ η b c
    position false m h ℓ η b c - U.val = -2*d h*(h^2*U.val+W) ∧
    t 2 - c 2 = π*d h*h^2*(y.val*U.rate-(2*m*y.val+y.rate)*U.val+m*y.val*W)-
      2*d h*h^2*c 2 ∧
    t 3 - c 3 = -π*d h*(j.val*U.rate-j.rate*U.val+m*j.val*W)-2*d h*h^2*c 3 := by
  dsimp only
  constructor
  · have hp := position_window false m h ℓ η b c
    simp [window_in m h ℓ b hη hq he,sign,←sub_eq_add_neg] at hp
    rw [hp]
    simp only [inPair,Pair.eval]
    ring
  · rw [conjugate_in m h ℓ hb hη hq he]
    constructor <;> simp [edge,sign,crossV,inPair,Pair.eval,th_add] <;> ring

end Transition.Crossover
