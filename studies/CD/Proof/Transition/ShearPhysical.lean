module
public import Transition.ShearMatrix

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open scoped Matrix

/-! Interpretation in the four physical coordinates (p,p′,w,ρ).
Here k = scale χ h multiplies w, and its reciprocal multiplies ρ. -/

def physical (z : ℝ) (s : State) : Coeff := ![s.P.val,s.P.rate,s.N / z,z * s.B]

def interface (k : ℝ) (x : Coeff) : Coeff := ![x 0,x 1,k*x 2,k⁻¹*x 3]

def F (out : Bool) (m z : ℝ) (b : Frame) (c : Coeff) : Coeff :=
  physical z (free out m (expand b c))

def unscaled (m T S z : ℝ) (b : Frame) (c : Coeff) : Coeff :=
  physical z (wall m T S 1 (expand b c))

theorem F_incoming (m z : ℝ) (b : Frame) (c : Coeff) :
    let s := expand b c
    F false m z b c = ![s.U.val,s.U.rate,(m*s.V.val+s.V.rate)/z,-z*s.V.val] := by
  simp [F,physical,free]

theorem F_outgoing (m z : ℝ) (b : Frame) (c : Coeff) :
    let s := expand b c
    F true m z b c = ![-s.U.val,-s.U.rate,(m*s.V.val-s.V.rate)/z,z*s.V.val] := rfl

theorem physical_interface (m T S k z : ℝ) (b : Frame) (c : Coeff) :
    physical z (wall m T S k (expand b c)) = interface k (unscaled m T S z b c) := by
  ext i
  fin_cases i <;> simp [physical,wall,interface,unscaled] <;> ring

lemma physical_injective {z : ℝ} (hz : z ≠ 0) : Function.Injective (physical z) := by
  rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨w,x⟩,y,s⟩ e
  have ha := congrFun e 0
  have hb := congrFun e 1
  have hc := congrFun e 2
  have hd := congrFun e 3
  simp [physical,hz] at ha hb hc hd
  simp [ha,hb,hc,hd]

/-- At every finite cut, the coefficients from E are exactly those
whose Kasner column equals the interface-adjusted wall column. -/
theorem E_iff {z χ : ℝ} {b : Frame} (hz : z ≠ 0) (hχ : 0 ≤ χ) (hb : b.valid)
    (out : Bool) (m h : ℝ) (c t : Coeff) :
    E out m χ h b *ᵥ c = t ↔
      F out m z b t = interface (scale χ h)
        (unscaled m (signedT out h) (sh h) z b c) := by
  rw [E_mulVec hb hχ,endpoint_iff hb,F,←physical_interface,(physical_injective hz).eq_iff]

theorem E_negative_iff {z χ : ℝ} {b : Frame} (hz : z ≠ 0) (hχ : 0 ≤ χ) (hb : b.valid)
    (m L : ℝ) (c t : Coeff) :
    E false m χ (decay m L) b *ᵥ c = t ↔
      F false m z b t = interface (scale χ (decay m L))
        (unscaled m (Real.tanh (m*(-L))) (Real.cosh (m*(-L)))⁻¹ z b c) := by
  rw [E_iff hz hχ hb,mul_neg,Real.tanh_neg,Real.cosh_neg]
  simp only [signedT,decay,(hyperbolic_eq (m*L)).1,(hyperbolic_eq (m*L)).2]
  rfl

theorem E_positive_iff {z χ : ℝ} {b : Frame} (hz : z ≠ 0) (hχ : 0 ≤ χ) (hb : b.valid)
    (m R : ℝ) (c t : Coeff) :
    E true m χ (decay m R) b *ᵥ c = t ↔
      F true m z b t = interface (scale χ (decay m R))
        (unscaled m (Real.tanh (m*R)) (Real.cosh (m*R))⁻¹ z b c) := by
  rw [E_iff hz hχ hb]
  simp [signedT,decay,(hyperbolic_eq (m*R)).1,(hyperbolic_eq (m*R)).2]

/-- The transfer is characterized by the existence of a single common
wall coefficient vector matching both prescribed endpoint data. -/
theorem transfer_iff {z₁ z₂ χ : ℝ} {a b : ℝ → Frame} {L R : ℝ}
    (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hχ : 0 ≤ χ) (ha : (a L).valid) (hb : (b R).valid)
    (m : ℝ) (u v : Coeff) :
    transfer m χ a b L R *ᵥ u = v ↔ ∃ c : Coeff,
      F false m z₁ (a L) u = interface (scale χ (decay m L))
        (unscaled m (Real.tanh (m*(-L))) (Real.cosh (m*(-L)))⁻¹ z₁ (a L) c) ∧
      F true m z₂ (b R) v = interface (scale χ (decay m R))
        (unscaled m (Real.tanh (m*R)) (Real.cosh (m*R))⁻¹ z₂ (b R) c) := by
  simp only [←E_negative_iff hz₁ hχ ha,←E_positive_iff hz₂ hχ hb,E_mulVec ha hχ,E_mulVec hb hχ]
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := endpoint_surjective ha hχ false m (decay m L) u
    rw [transfer_endpoint hχ ha hb] at h
    exact ⟨c,rfl,h⟩
  · rintro ⟨c,rfl,rfl⟩
    exact transfer_endpoint hχ ha hb c

end Transition.Shear
