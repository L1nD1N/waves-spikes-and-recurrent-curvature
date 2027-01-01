module
public import Transition.Shear

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! The common longitudinal shift and transverse change of scale.
All endpoint identities here use the orthonormal prescription χ = 0. -/

def shift (ℓ : ℝ) (p : Pair) : Pair :=
  ⟨p.J,⟨p.Y.val-ℓ*p.J.val,p.Y.rate-ℓ*p.J.rate⟩⟩

def rescaled (ℓ η : ℝ) (b : Frame) : Frame :=
  ⟨shift ℓ b.zero,
    ⟨⟨b.trans.J.val/η,b.trans.J.rate/η⟩,⟨η*b.trans.Y.val,η*b.trans.Y.rate⟩⟩⟩

def conjugate (out : Bool) (m h ℓ η : ℝ) (b : Frame) (c : Coeff) : Coeff :=
  normalize ℓ η (endpoint out m 0 h b (restore ℓ η c))

variable {η q z : ℝ} {b : Frame}

theorem shift_valid {p : Pair} (hp : p.valid) (ℓ : ℝ) : (shift ℓ p).valid := by
  unfold Pair.valid at *
  rw [←hp]
  simp only [bracket,shift]
  ring

theorem rescaled_valid (hb : b.valid) (ℓ : ℝ) (hη : η ≠ 0) : (rescaled ℓ η b).valid := by
  refine ⟨shift_valid hb.1 ℓ,?_⟩
  unfold Pair.valid
  rw [←show bracket b.trans.J b.trans.Y = wr from hb.2]
  simp only [bracket,rescaled]
  field_simp

theorem expand_rescaled (ℓ η : ℝ) (b : Frame) (c : Coeff) :
    expand (rescaled ℓ η b) c = expand b (restore ℓ η c) := by
  simp [expand,rescaled,shift,restore,Pair.eval]
  constructor <;> constructor <;> ring

theorem read_rescaled (ℓ η : ℝ) (b : Frame) (s : Seed) :
    read (rescaled ℓ η b) s = normalize ℓ η (read b s) := by
  ext i
  fin_cases i <;> simp [Shear.read,rescaled,shift,Shear.normalize,bracket] <;> ring

theorem conjugate_eq (out : Bool) (m h ℓ η : ℝ) (b : Frame) (c : Coeff) :
    conjugate out m h ℓ η b c = endpoint out m 0 h (rescaled ℓ η b) c := by
  simp only [conjugate,endpoint,expand_rescaled,read_rescaled]

theorem conjugate_form (hb : b.valid) (hη : η ≠ 0) (out : Bool) (m h ℓ : ℝ) (c t : Coeff) :
    form (conjugate out m h ℓ η b c) (conjugate out m h ℓ η b t) = form c t := by
  rw [conjugate_eq,conjugate_eq]
  exact endpoint_form (rescaled_valid hb ℓ hη) le_rfl _ _ _ _ _

/-- On the outgoing side h′ = -m h, on the incoming side h′ = m h.
The rate of each weighted jet uses the time orientation of the wall. -/
def sign (out : Bool) : ℝ := if out then 1 else -1

def oriented (out : Bool) (m h : ℝ) (v : Jet) : Jet :=
  ⟨h*v.val,h*(v.rate-sign out*m*v.val)⟩

def window (out : Bool) (m h : ℝ) (p : Pair) : Pair :=
  ⟨oriented out m h p.J,oriented out m h p.Y⟩

theorem window_eval (out : Bool) (m h : ℝ) (p : Pair) (a c : ℝ) :
    (window out m h p).eval a c = oriented out m h (p.eval a c) := by
  simp only [window,oriented,Pair.eval,Jet.mk.injEq]
  constructor <;> ring

/-- Pairs (j,j′), (y,y′) with q = z^m. -/
def regular (m q : ℝ) (p : Pair) : Jet :=
  ⟨p.J.val/q,(p.J.rate+m*p.J.val)/q⟩

def singular (m q : ℝ) (p : Pair) : Jet :=
  ⟨q*p.Y.val,q*(p.Y.rate-m*p.Y.val)⟩

def outPair (m h : ℝ) (j y : Jet) : Pair :=
  ⟨⟨h^2*j.val,h^2*(j.rate-2*m*j.val)⟩,y⟩

def inPair (m h : ℝ) (j y : Jet) : Pair :=
  ⟨j,⟨h^2*y.val,h^2*(y.rate+2*m*y.val)⟩⟩

theorem window_out (m h ℓ : ℝ) (b : Frame) (hη : η ≠ 0) (hq : q ≠ 0) (he : q = η*h) :
    window true m h (rescaled ℓ η b).trans =
      outPair m h (regular m q b.trans) (singular m q b.trans) := by
  have hh : h ≠ 0 := right_ne_zero_of_mul (he ▸ hq : η*h ≠ 0)
  rw [he]
  simp [window,oriented,rescaled,outPair,regular,singular,sign]
  repeat' constructor
  all_goals field_simp
  ring

theorem window_in (m h ℓ : ℝ) (b : Frame) (hη : η ≠ 0) (hq : q ≠ 0) (he : η = q*h) :
    window false m h (rescaled ℓ η b).trans =
      inPair m h (regular m q b.trans) (singular m q b.trans) := by
  have hh : h ≠ 0 := right_ne_zero_of_mul (he ▸ hη : q*h ≠ 0)
  rw [he]
  simp [window,oriented,rescaled,inPair,regular,singular,sign]
  repeat' constructor
  all_goals field_simp
  ring

theorem zin_pow {κ : ℝ} (hk : 0 < κ) (m L : ℝ) :
    κ^m = (zin κ L)^m * decay m L := by
  have he := zout_pow hk m (-L)
  simp only [zout,neg_neg,decay,mul_neg] at he
  rw [zin,he,decay,mul_assoc,←Real.exp_add]
  simp

/-- Chain rule along z′ = −z. These are oriented time derivatives. -/
theorem regular_deriv {p : ℝ → Pair} {u : ℝ → ℝ} {m t : ℝ}
    (hu : HasDerivAt u (-u t) t) (hn : 0 < u t)
    (hj : HasDerivAt (fun x => (p x).J.val) (p t).J.rate t) :
    HasDerivAt (fun x => (regular m (u x ^ m) (p x)).val)
      (regular m (u t ^ m) (p t)).rate t := by
  have h := hu.rpow_const (p := m) (Or.inl hn.ne')
  have he : u t ^ (m - 1) = u t ^ m / u t := Real.rpow_sub_one hn.ne' _
  rw [he] at h
  convert! hj.div h (by positivity) using 1
  simp only [regular]
  field_simp
  ring

theorem singular_deriv {p : ℝ → Pair} {u : ℝ → ℝ} {m t : ℝ}
    (hu : HasDerivAt u (-u t) t) (hn : 0 < u t)
    (hy : HasDerivAt (fun x => (p x).Y.val) (p t).Y.rate t) :
    HasDerivAt (fun x => (singular m (u x ^ m) (p x)).val)
      (singular m (u t ^ m) (p t)).rate t := by
  have h := hu.rpow_const (p := m) (Or.inl hn.ne')
  rw [Real.rpow_sub_one hn.ne'] at h
  convert! h.mul hy using 1
  simp only [singular]
  field_simp
  ring

end Transition.Crossover
