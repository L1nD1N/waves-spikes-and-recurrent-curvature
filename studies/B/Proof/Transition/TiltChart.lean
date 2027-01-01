module
public import Transition.TiltBackground

@[expose] public section
noncomputable section
namespace Transition.Tilt.VI

/-! # The real change of coordinates at first order

Use w = C/H and l = d_* > 0. Take the spatial area derivative A = a/w
from AC = Ha. Then c = d_* C/(Hd) and h = A/d_*.
For a first jet (u,v) = (∂τ f,∂Z f), the two differential operators below
are ∂s and c ∂θ. This calculation uses the rescaled original frame. -/

variable (q : VI) (l w : ℝ)

def speed := l*w/q.d
def tilt := q.a/w/l
def thetaPrime := l*q.a*w/q.d

def D (u v : ℝ) := (q.d*u-q.a*w*v)/q.delta
def E (u v : ℝ) := (-q.a*u+q.d*w*v)/q.delta

theorem h_eq (hl : l ≠ 0) (hw : w ≠ 0) (hd : q.d ≠ 0) :
    (q.base (q.speed l w)).h = q.tilt l w := by
  simp only [base, speed, tilt]
  field_simp

theorem jacobian (hl : l ≠ 0) (hw : w ≠ 0) (hd : q.d ≠ 0) :
    q.d*l - q.a/w*q.thetaPrime l w = l*q.delta/q.d ∧
    q.d - q.tilt l w*q.thetaPrime l w = q.delta/q.d := by
  unfold tilt thetaPrime delta
  constructor <;> field_simp

/-- After dividing by H² the inverse metric in τ,Z is diag(−1,w²).
The new one-forms ds and dθ are orthogonal with the given lengths. -/
theorem inverse_metric (hw : w ≠ 0) (hd : q.d ≠ 0) :
    -q.d^2 + w^2*(q.a/w)^2 = -q.delta ∧
    -q.d*q.thetaPrime l w + w^2*(q.a/w)*l = 0 ∧
    -(q.thetaPrime l w)^2 + w^2*l^2 = (q.speed l w)^2*q.delta := by
  unfold thetaPrime speed delta
  constructor
  · field_simp
    ring
  constructor <;> field_simp <;> ring

theorem inverse_jet (hw : w ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0) :
    q.D w q.d (q.a/w) = 1 ∧ q.E w q.d (q.a/w) = 0 ∧
    q.D w (q.thetaPrime l w) l = 0 ∧ q.E w (q.thetaPrime l w) l = q.speed l w := by
  unfold D E thetaPrime speed
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> unfold delta <;> ring

/-- Evaluation on the P jet and the scaled Q jet. Here
P = −2 log P_frame − 4AZ + s, exp(P) Qτ = 2√3 b and
w exp(P) QZ = 2√3 n by the time and spatial frame brackets. -/
theorem shear_jet (hw : w ≠ 0) (hΔ : q.delta ≠ 0) :
    ![q.D w (q.d-2*(1+q.x)) (-3*q.a/w)-1,
      q.D w (2*rho*q.b) (2*rho*q.n/w),
      q.E w (q.d-2*(1+q.x)) (-3*q.a/w),
      q.E w (2*rho*q.b) (2*rho*q.n/w)] = q.U := by
  funext i
  fin_cases i <;> simp [D,E,U,num] <;> field_simp
  · unfold delta
    ring
  all_goals ring

/-- The matched spatial coordinate is ζ = θ − L(t) = d_* Z.
For R = exp(−ŝ) the identity dR/dτ = −d_* C/H fixes the matched time. -/
theorem matched_clock (hl : l ≠ 0) (hw : w ≠ 0) (hd : q.d ≠ 0) (hΔ : q.delta ≠ 0)
    {R : ℝ} (hR : R ≠ 0) :
    (q.base (q.speed l w)).shiftRate * (q.delta/q.d) = q.thetaPrime l w ∧
    R*(q.base (q.speed l w)).logRate R * (q.delta/q.d) = l*w := by
  have hc : q.speed l w ≠ 0 := div_ne_zero (mul_ne_zero hl hw) hd
  rw [Base.shiftRate,Base.logRate,q.tilt_sq hc hd,q.base_e hc]
  simp only [base, speed, thetaPrime]
  constructor <;> field_simp

/-- The twist written with frame factors P,Q,H, using the sign of J_R. -/
def twist (P Q H : ℝ) := -2*rho*H*q.r/(P*Q^2)

theorem twist_ne {P Q H : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0) (hH : H ≠ 0) (hr : q.r ≠ 0) :
    q.twist P Q H ≠ 0 := by
  unfold twist rho
  positivity

theorem twist_rate :
    (3-2*q.S) + (2*q.S-q.x-2*q.z) - (1+q.x) - 2*(1-q.x-q.z) = 0 := by
  ring

/-- In the frame variables exp(2β+2s) = P²Q⁴/(H²Δ). -/
theorem twist_strength {P Q H : ℝ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hH : H ≠ 0) (hΔ : q.delta ≠ 0) :
    (q.twist P Q H)^2 * (P^2*Q^4/(H^2*q.delta)) = q.N := by
  unfold twist N
  field_simp
  ring_nf
  rw [rho_sq]
  ring

end Transition.Tilt.VI
