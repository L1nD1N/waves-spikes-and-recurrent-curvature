module
public import Transition.WeylEndpoint
public import Transition.WallBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # Exact subtraction of the free outgoing direction

In the transverse Bessel branch let V = γ (1+T) ψ / S and
V' = γ (1+T) (m ψ - ω) / S. For a normalized function ψ of the
instantaneous frequency z this corresponds to ω = z ∂ψ/∂z. -/

def longitudinal (T ψ : ℝ) := -(1+T)*ψ
def velocity (m T S ψ ω : ℝ) := -m*S^2*ψ + (1+T)*ω

def freeH (m T S ω : ℝ) := (1+T)*ω/(m*S^2)
def freeX (m T S z ψ : ℝ) := (1+T)*z^2*ψ/(m*S^2)

def wallH (m T S ψ ω : ℝ) := -T*ψ + T*freeH m T S ω
def wallX (m T S z ψ : ℝ) := T * freeX m T S z ψ

/-- All mode inputs to the curvature projection, with the normalization
by γ and by h = m S in the magnetic directions. -/
theorem modal_inputs {m T S z γ : ℝ} (hm : m ≠ 0) (hs : S ≠ 0) (hz : z ≠ 0)
    (hg : γ ≠ 0) (ht : S^2 + T^2 = 1) (ψ ω : ℝ) :
    let V := γ * (1+T) * ψ / S
    let Vd := γ * (1+T) * (m*ψ-ω) / S
    let y := Wall.toWall m T S z ![0,0,V,Vd]
    y 0 / γ = longitudinal T ψ ∧
    y 1 / γ = velocity m T S ψ ω ∧
    (m*S*y 0 + z*y 2) / (m*S*γ) = wallH m T S ψ ω ∧
    z*y 3 / (m*S*γ) = wallX m T S z ψ ∧
    (m*V-Vd) / (m*S*γ) = freeH m T S ω ∧
    z^2*V / (m*S*γ) = freeX m T S z ψ := by
  simp only [Wall.toWall_eq, Wall.beta, Wall.numerator, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val,
    longitudinal,velocity,wallH,wallX,freeH,freeX]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination γ*m*ψ*ht
  · field_simp
    linear_combination -γ*m*ψ*ht
  · field_simp
    ring
  · field_simp
    ring
  · field_simp

theorem H_subtract {m T S : ℝ} (hm : m ≠ 0) (hs : S ≠ 0)
    (ht : S^2 + T^2 = 1) (ψ ω : ℝ) :
    wallH m T S ψ ω - freeH m T S ω = -T*ψ - ω/m := by
  unfold wallH freeH
  field_simp
  linear_combination ω*ht

theorem X_subtract {m T S : ℝ} (hm : m ≠ 0) (hs : S ≠ 0)
    (ht : S^2 + T^2 = 1) (z ψ : ℝ) :
    wallX m T S z ψ - freeX m T S z ψ = -z^2*ψ/m := by
  unfold wallX freeX
  field_simp
  linear_combination z^2*ψ*ht

/-- Exact free subtraction at the level of the magnetic pair. -/
theorem magnetic_subtract {m T S : ℝ} (hm : m ≠ 0) (hs : S ≠ 0)
    (ht : S^2 + T^2 = 1) (z ψ ω w : ℝ) :
    wallH m T S ψ ω + w * wallX m T S z ψ -
      (freeH m T S ω + w * freeX m T S z ψ) = -T*ψ - (ω + w*z^2*ψ)/m := by
  linear_combination H_subtract hm hs ht ψ ω + w * X_subtract hm hs ht z ψ

def freeCoeff (m : ℝ) := (m+2) / ((m-1)*(2-m)*(4-m))
def scale (m : ℝ) := ((2-m)/m)^2

def coeff (s : Degree) (m : ℝ) :=
  match s with
  | .quad => freeCoeff m
  | .cube => scale m * freeCoeff m

theorem coeff_eq (s : Degree) {m : ℝ} (hm : 0 < m) (hm₂ : m < 2) (hm₁ : m ≠ 1) :
    1/(m*(m-1)) + 2*weight s (1-m)/m = coeff s m := by
  have hn : m-1 ≠ 0 := sub_ne_zero.mpr hm₁
  have ht : 2-m ≠ 0 := by linarith
  have hh : 4-m ≠ 0 := by linarith
  cases s <;> dsimp only [coeff,weight,scale,freeCoeff] <;>
    rw [show 1-m+3 = 4-m by ring]
  · rw [show 1-m+1 = 2-m by ring]
    field_simp
    ring
  · rw [show 1-m-1 = -m by ring]
    field_simp
    ring

def response (s : Degree) (m r : ℝ) :=
  -factor m + coeff s m * r^2

/-- Both curvature coefficients include the spatial curl and the clock shift.
The factor r denotes z/S in the outgoing limit. -/
theorem outgoing (s : Degree) {m : ℝ} (hm : 0 < m) (hm₂ : m < 2)
    (hm₁ : m ≠ 1) (r : ℝ) :
    contrast s (1-m) 0 m 1 0 (-1+r^2/(m*(m-1))) 0 (2*r^2/m) (-2) =
      slope s (1-m) * response s m r := by
  rw [contrast_zero s (by linarith : 1-m-1 ≠ 0) (by linarith) (by linarith)]
  unfold response
  rw [← coeff_eq s hm hm₂ hm₁, ← clock_correction]
  ring

theorem free_outgoing (s : Degree) {m : ℝ} (hm : 0 < m) (hm₂ : m < 2)
    (hm₁ : m ≠ 1) (r : ℝ) :
    dRead s (1-m) 0 0 (r^2/(m*(m-1))) 0 (2*r^2/m) =
      slope s (1-m) * (coeff s m * r^2) := by
  rw [dRead_zero s (by linarith : 1-m-1 ≠ 0) (by linarith) (by linarith),
    ← coeff_eq s hm hm₂ hm₁]
  ring

theorem outgoing_subtract (s : Degree) {m : ℝ} (hm : 0 < m) (hm₂ : m < 2)
    (hm₁ : m ≠ 1) (r : ℝ) :
    contrast s (1-m) 0 m 1 0 (-1+r^2/(m*(m-1))) 0 (2*r^2/m) (-2) -
      dRead s (1-m) 0 0 (r^2/(m*(m-1))) 0 (2*r^2/m) =
      -factor m * slope s (1-m) := by
  rw [outgoing s hm hm₂ hm₁, free_outgoing s hm hm₂ hm₁, response]
  ring

theorem scale_ne_one {m : ℝ} (hm : 0 < m) (hm₁ : m ≠ 1) : scale m ≠ 1 := by
  unfold scale
  rw [div_pow]
  intro h
  have := (div_eq_iff (pow_ne_zero 2 hm.ne')).mp h
  exact hm₁ (by nlinarith)

/-- Separation works even at a zero of either of the two readouts. -/
theorem separate {m : ℝ} (hm : 0 < m) (hm₁ : m ≠ 1) (r : ℝ) :
    (response .cube m r - scale m * response .quad m r) / (1-scale m) = -factor m ∧
    (response .quad m r - response .cube m r) / (1-scale m) = freeCoeff m * r^2 := by
  have hd := sub_ne_zero.mpr (scale_ne_one hm hm₁).symm
  constructor <;> rw [div_eq_iff hd] <;> dsimp [response,coeff] <;> ring

theorem joint_nonzero {m : ℝ} (hm : 0 < m) (hm₁ : m ≠ 1) (r : ℝ) :
    response .quad m r ≠ 0 ∨ response .cube m r ≠ 0 := by
  by_contra! h
  have ha := (separate hm hm₁ r).1
  simp [h.1,h.2] at ha
  linarith [factor_pos m]

theorem cancellation {m r : ℝ} (hm : 1 < m) (hm₂ : m < 2)
    (hr : r^2 = factor m * (m-1)*(2-m)*(4-m)/(m+2)) :
    response .quad m r = 0 ∧ response .cube m r = -(1-scale m)*factor m ∧
    response .cube m r ≠ 0 := by
  have ha : 0 < m := by linarith
  have hb : m-1 ≠ 0 := by linarith
  have hc : 2-m ≠ 0 := by linarith
  have hd : 4-m ≠ 0 := by linarith
  have hz : response .quad m r = 0 := by
    dsimp [response,coeff,freeCoeff]
    rw [hr]
    field_simp
    ring
  refine ⟨hz, ?_, (joint_nonzero ha hm.ne' r).resolve_left (not_not.mpr hz)⟩
  have hh := (separate ha hm.ne' r).1
  rw [hz, mul_zero, sub_zero, div_eq_iff (sub_ne_zero.mpr (scale_ne_one ha hm.ne').symm)] at hh
  rw [hh]
  ring

end Transition.Weyl

