module
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

/-!
Finite-frequency scattering for the two real oscillator pairs.
A jet consists of a scalar and its time derivative (the Bessel time
derivative is -z times the argument derivative). The supplied frames
hold the two order-zero and the two order-m jets, respectively.
-/

abbrev Coeff := Fin 4 → ℝ
structure Jet where
  val : ℝ
  rate : ℝ

structure Pair where
  J : Jet
  Y : Jet

structure Frame where
  zero : Pair
  trans : Pair

structure Seed where
  U : Jet
  V : Jet

/-- Transverse components are stored as N = z w and B = ρ/z.
This diagonal change preserves the Wronskian at every z ≠ 0. -/
structure State where
  P : Jet
  N : ℝ
  B : ℝ

def wr : ℝ := -2 / π
theorem wr_ne : wr ≠ 0 := by unfold wr; have := Real.pi_pos; positivity

def bracket (f g : Jet) := f.val*g.rate - f.rate*g.val
def Pair.valid (b : Pair) : Prop := bracket b.J b.Y = wr
def Frame.valid (b : Frame) : Prop := b.zero.valid ∧ b.trans.valid

def Pair.eval (b : Pair) (a c : ℝ) : Jet :=
  ⟨a*b.J.val+c*b.Y.val, a*b.J.rate+c*b.Y.rate⟩

def expand (b : Frame) (c : Coeff) : Seed :=
  ⟨b.zero.eval (c 0) (c 1), b.trans.eval (c 2) (c 3)⟩

def read (b : Frame) (s : Seed) : Coeff :=
  ![-bracket b.zero.Y s.U / wr, bracket b.zero.J s.U / wr,
    -bracket b.trans.Y s.V / wr, bracket b.trans.J s.V / wr]

lemma left (b : Pair) (hb : b.valid) (a c : ℝ) :
    bracket b.J (b.eval a c) = c*wr := by
  rw [← show bracket b.J b.Y = wr from hb]
  simp only [bracket, Pair.eval]
  ring

lemma right (b : Pair) (hb : b.valid) (a c : ℝ) :
    bracket b.Y (b.eval a c) = -a*wr := by
  rw [← show bracket b.J b.Y = wr from hb]
  simp only [bracket, Pair.eval]
  ring

theorem read_expand {b : Frame} (hb : b.valid) (c : Coeff) : read b (expand b c) = c := by
  ext i
  fin_cases i <;>
    simp [read, expand, left _ hb.1, right _ hb.1, left _ hb.2, right _ hb.2, wr_ne]

lemma Pair.recover {b : Pair} (hb : b.valid) (f : Jet) :
    b.eval (-bracket b.Y f / wr) (bracket b.J f / wr) = f := by
  have hn := wr_ne
  unfold valid bracket at hb
  cases f
  simp only [Pair.eval, bracket, Jet.mk.injEq]
  constructor <;> field_simp <;> rw [← hb] <;> ring

theorem expand_read {b : Frame} (hb : b.valid) (s : Seed) : expand b (read b s) = s := by
  simp [expand,read,Pair.recover hb.1,Pair.recover hb.2]

/-- Free columns after the Bessel recurrences. The signed orders are
m-1 for the outgoing comparison and m+1 for the incoming comparison. -/
def free (out : Bool) (m : ℝ) (s : Seed) : State :=
  if out then ⟨⟨-s.U.val,-s.U.rate⟩,m*s.V.val-s.V.rate,s.V.val⟩
  else ⟨s.U,m*s.V.val+s.V.rate,-s.V.val⟩

def project (out : Bool) (m : ℝ) (y : State) : Seed :=
  if out then ⟨⟨-y.P.val,-y.P.rate⟩,⟨y.B,m*y.B-y.N⟩⟩
  else ⟨y.P,⟨-y.B,y.N+m*y.B⟩⟩

lemma free_project (out : Bool) (m : ℝ) (y : State) :
    free out m (project out m y) = y := by
  cases out <;> simp [free, project]

lemma project_free (out : Bool) (m : ℝ) (s : Seed) :
    project out m (free out m s) = s := by
  cases out <;> simp [free, project]

/-- Exact wall with T=tanh(mt), S=sech(mt), k the multiplier of w.
Use k=1 in orthonormal frames or k=1+h² in fixed Killing coordinates. -/
def wall (m T S k : ℝ) (s : Seed) : State :=
  let β := -S*s.U.val + T*s.V.val
  ⟨⟨-T*s.U.val-S*s.V.val, -T*s.U.rate-S*s.V.rate+m*S*β⟩,
    k*(S*s.U.rate + m*s.V.val - T*s.V.rate), k⁻¹*β⟩

def d (h : ℝ) := (1+h^2)⁻¹
def th (h : ℝ) := (1-h^2)*d h
def sh (h : ℝ) := 2*h*d h
def scale (χ h : ℝ) := 1 + χ*h^2

lemma d_eq (h : ℝ) : (1+h^2)*d h = 1 := mul_inv_cancel₀ (by positivity)
lemma th_add (h : ℝ) : th h = 1-2*h^2*d h := by
  unfold th
  linear_combination d_eq h

lemma hyperbolic (h : ℝ) : th h ^ 2 + sh h ^ 2 = 1 := by
  unfold th sh d
  field_simp
  ring

lemma hyperbolic_eq (x : ℝ) :
    th (Real.exp (-x)) = Real.tanh x ∧ sh (Real.exp (-x)) = (Real.cosh x)⁻¹ := by
  have hx := Real.exp_pos x
  rw [Real.tanh_eq,Real.cosh_eq, Real.exp_neg]
  simp only [th, sh, d]
  constructor <;> field_simp

lemma scale_ne {χ : ℝ} (hχ : 0 ≤ χ) (h : ℝ) : scale χ h ≠ 0 := by
  unfold scale
  positivity

def signedT (out : Bool) (h : ℝ) := if out then th h else -th h

def raw (out : Bool) (m χ h : ℝ) (s : Seed) : Seed :=
  project out m (wall m (signedT out h) (sh h) (scale χ h) s)

/-- All four matching coefficients F_±⁻¹ D H c. -/
def endpoint (out : Bool) (m χ h : ℝ) (b : Frame) (c : Coeff) : Coeff :=
  read b (raw out m χ h (expand b c))

theorem endpoint_iff {b : Frame} (hb : b.valid) (out : Bool) (m χ h : ℝ)
    (c t : Coeff) :
    endpoint out m χ h b c = t ↔
      free out m (expand b t) = wall m (signedT out h) (sh h) (scale χ h) (expand b c) := by
  constructor
  · rintro rfl
    rw [endpoint,expand_read hb,raw,free_project]
  · intro he
    rw [endpoint,raw,←he,project_free,read_expand hb]

/-- Canonical alternating forms on state, seed and coefficient space. -/
def omega (x y : State) := bracket x.P y.P + x.N*y.B - x.B*y.N
def seedForm (s t : Seed) := bracket s.U t.U + bracket s.V t.V
def form (a b : Coeff) := a 0*b 1 - a 1*b 0 + (a 2*b 3-a 3*b 2)

lemma omega_free (out : Bool) (m : ℝ) (s t : Seed) :
    omega (free out m s) (free out m t) = seedForm s t := by
  cases out <;> simp [free,omega,bracket,seedForm] <;> ring

lemma omega_wall {T S k : ℝ} (m : ℝ) (h : T^2+S^2 = 1) (hk : k ≠ 0) (s t : Seed) :
    omega (wall m T S k s) (wall m T S k t) = seedForm s t := by
  simp only [wall,omega,bracket,seedForm]
  field_simp
  linear_combination
    (s.U.val*t.U.rate-s.U.rate*t.U.val + (s.V.val*t.V.rate-s.V.rate*t.V.val) -
      m*S*(s.U.val*t.V.val-s.V.val*t.U.val)) * h

lemma bracket_eval {b : Pair} (hb : b.valid) (a c x y : ℝ) :
    bracket (b.eval a c) (b.eval x y) = wr * (a*y-c*x) := by
  rw [← show bracket b.J b.Y = wr from hb]
  simp only [bracket,Pair.eval]
  ring

lemma expand_form {b : Frame} (hb : b.valid) (c t : Coeff) :
    seedForm (expand b c) (expand b t) = wr * form c t := by
  simp only [expand, seedForm,bracket_eval hb.1,bracket_eval hb.2,form,mul_add]

/-- The matching preserves the coefficient symplectic form exactly,
at finite cut and on either sign of the epoch. -/
theorem endpoint_form {b : Frame} (hb : b.valid) {χ : ℝ} (hχ : 0 ≤ χ)
    (out : Bool) (m h : ℝ) (c t : Coeff) :
    form (endpoint out m χ h b c) (endpoint out m χ h b t) = form c t := by
  have ht : signedT out h ^ 2 + sh h ^ 2 = 1 := by
    cases out <;> simpa [signedT] using hyperbolic h
  have he (v : Coeff) := (endpoint_iff hb out m χ h v _).mp rfl
  apply mul_left_cancel₀ wr_ne
  rw [←expand_form hb,←omega_free out m,he,he,omega_wall m ht (scale_ne hχ h),expand_form hb]

/-- The limiting shear, with α = 2 C/η and β = π m C²/η². -/
def shear (α β : ℝ) (c : Coeff) : Coeff :=
  ![c 0-α*c 3,c 1,c 2-α*c 1-β*c 3,c 3]

theorem shear_form (α β : ℝ) (c t : Coeff) :
    form (shear α β c) (shear α β t) = form c t := by
  simp [shear,form]
  ring

theorem shear_inverse (α β : ℝ) (c : Coeff) :
    shear (-α) (-β) (shear α β c) = c := by
  ext i
  fin_cases i <;> simp [shear]
  ring

end Transition.Shear
