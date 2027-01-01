module
public import Transition.ShearPhysical
public import Transition.ShearScalar
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open scoped Matrix

/-! Fixed-frequency Kasner comparison for the explicit wall.
The theorem is conditional only on the scalar data in ScalarInputs.
The two cuts are independent, with L,R tending to +∞. -/

def leading (m : ℝ) : ℝ := (2:ℝ)^m * Real.Gamma m / π

def scattering (m κ χ : ℝ) (b : ℝ → Frame) (L R : ℝ) : Mat :=
  transfer m χ (fun t => b (zin κ t)) (fun t => b (zout κ t)) L R

def kasner (m κ : ℝ) : Coeff → Coeff :=
  shear (2*leading m / κ^m) (π*m*leading m^2 / (κ^m)^2)

theorem kasner_apply (m κ : ℝ) (c : Coeff) :
    kasner m κ c = ![c 0-2*leading m*c 3 / κ^m,c 1,
      c 2-2*leading m*c 1 / κ^m-π*m*leading m^2*c 3 / (κ^m)^2,c 3] := by
  ext i
  fin_cases i <;> simp [kasner,shear,div_eq_mul_inv] <;> ring

lemma kasner_eq (m κ : ℝ) :
    kasner m κ = shear (2*(leading m / κ^m)) (π*m*(leading m / κ^m)^2) := by
  rw [kasner,div_pow,mul_div_assoc,mul_div_assoc]

variable {m κ χ : ℝ} {b : ℝ → Frame}

theorem kasner_form (m κ : ℝ) (c t : Coeff) :
    form (kasner m κ c) (kasner m κ t) = form c t :=
  shear_form _ _ _ _

/-- The two separate comparison limits, in the unscaled free basis. -/
theorem scattering_endpoints (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (hb : ScalarInputs m (leading m) b) :
    Tendsto (fun L => E false m χ (decay m L) (b (zin κ L))) atTop (𝓝 1) ∧
    Tendsto (fun R => E true m χ (decay m R) (b (zout κ R))) atTop
      (𝓝 (columns (kasner m κ))) := by
  rw [kasner_eq]
  exact ⟨E_incoming_limit hm hk χ (hb.incoming hk), E_outgoing_limit hm hχ (hb.outgoing hk)⟩

/-- Both canonical matching prescriptions have the same fixed-frequency
limit. It suffices that the scale factor is 1+χ exp(-2m|t|) with χ ≥ 0. -/
theorem scattering_matrix_limit (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (hb : ScalarInputs m (leading m) b) :
    Tendsto (fun p : ℝ × ℝ => scattering m κ χ b p.1 p.2) atTop
      (𝓝 (columns (kasner m κ))) := by
  rw [kasner_eq]
  exact transfer_limit hm hk hχ (hb.incoming hk) (hb.outgoing hk)

/-- All four free coefficients, including the quadratic inverse power
of η = κ^m in the A component. -/
theorem scattering_limit (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (hb : ScalarInputs m (leading m) b) (c : Coeff) :
    Tendsto (fun p : ℝ × ℝ => scattering m κ χ b p.1 p.2 *ᵥ c) atTop
      (𝓝 (![c 0-2*leading m*c 3 / κ^m,c 1,
        c 2-2*leading m*c 1 / κ^m-π*m*leading m^2*c 3 / (κ^m)^2,c 3] : Coeff)) := by
  rw [←kasner_apply,kasner_eq]
  exact transfer_coeff_limit hm hk hχ (hb.incoming hk) (hb.outgoing hk) c

/-- Symplectic reparametrization by the transverse frequency scale η
and the arbitrary common longitudinal shift ℓ. -/
def normalize (ℓ η : ℝ) (c : Coeff) : Coeff := ![c 0+ℓ*c 1,c 1,η*c 2,c 3/η]
def restore (ℓ η : ℝ) (c : Coeff) : Coeff := ![c 0-ℓ*c 1,c 1,c 2/η,η*c 3]

theorem normalize_form (ℓ : ℝ) {η : ℝ} (hη : η ≠ 0) (c t : Coeff) :
    form (normalize ℓ η c) (normalize ℓ η t) = form c t := by
  simp [normalize,form]
  field_simp
  ring

theorem normalize_restore (ℓ : ℝ) {η : ℝ} (hη : η ≠ 0) (c : Coeff) :
    normalize ℓ η (restore ℓ η c) = c := by
  ext i
  fin_cases i <;> simp [normalize,restore,hη,mul_div_cancel₀]

theorem normalized_kasner (m ℓ : ℝ) (hk : 0 < κ) (c : Coeff) :
    normalize ℓ (κ^m) (kasner m κ (restore ℓ (κ^m) c)) =
      shear (2*leading m) (π*m*leading m^2) c := by
  have hp := Real.rpow_pos_of_pos hk m
  ext i
  fin_cases i <;> simp [normalize,restore,kasner,shear] <;> field_simp
  ring

theorem normalized_scattering_limit (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (hb : ScalarInputs m (leading m) b) (ℓ : ℝ) (c : Coeff) :
    Tendsto (fun p : ℝ × ℝ => normalize ℓ (κ^m)
      (scattering m κ χ b p.1 p.2 *ᵥ restore ℓ (κ^m) c)) atTop
      (𝓝 (shear (2*leading m) (π*m*leading m^2) c)) := by
  have h := scattering_limit hm hk hχ hb (restore ℓ (κ^m) c)
  rw [←kasner_apply] at h
  have hc : Continuous (normalize ℓ (κ^m)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [normalize] <;> fun_prop
  rw [←normalized_kasner m ℓ hk]
  exact (hc.tendsto _).comp h

end Transition.Shear
