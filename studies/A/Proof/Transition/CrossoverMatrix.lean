module
public import Transition.CrossoverScalar

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! The exact normalized finite transfer. Both cuts use a single
matching scale and a single longitudinal shift. -/

def plus (m κ ℓ R : ℝ) (b : ℝ → Frame) : Mat :=
  columns (conjugate true m (decay m R) ℓ (κ^m) (b (zout κ R)))

def minus (m κ ℓ L : ℝ) (b : ℝ → Frame) : Mat :=
  columns (conjugate false m (decay m L) ℓ (κ^m) (b (zin κ L)))

def scaled (m κ ℓ L R : ℝ) (b : ℝ → Frame) : Mat :=
  plus m κ ℓ R b * (minus m κ ℓ L b)⁻¹

variable {m κ k B C : ℝ} {b : ℝ → Frame}

lemma restore_normalize (ℓ : ℝ) {η : ℝ} (hη : η ≠ 0) (c : Coeff) :
    restore ℓ η (Shear.normalize ℓ η c) = c := by
  ext i
  fin_cases i <;> simp [restore,Shear.normalize,hη,mul_div_cancel₀]

theorem scaled_apply (m ℓ L R : ℝ) (hk : 0 < κ)
    (hi : (b (zin κ L)).valid) (ho : (b (zout κ R)).valid) (c : Coeff) :
    scaled m κ ℓ L R b *ᵥ c =
      Shear.normalize ℓ (κ^m) (scattering m κ 0 b L R *ᵥ restore ℓ (κ^m) c) := by
  have hn := (Real.rpow_pos_of_pos hk m).ne'
  have hu : IsUnit (minus m κ ℓ L b) :=
    columns_unit (conjugate_form hi hn false m (decay m L) ℓ)
  obtain ⟨v,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu c
  rw [scaled,Matrix.mulVec_mulVec,mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),mul_one,
    plus,minus,columns_mulVec (conjugate_form ho hn _ _ _ _),
    columns_mulVec (conjugate_form hi hn _ _ _ _),conjugate,conjugate,restore_normalize ℓ hn,
    scattering,transfer_endpoint (a := fun t => b (zin κ t)) (b := fun t => b (zout κ t))
      (L := L) (R := R) le_rfl hi ho]

lemma scaled_form (m ℓ L R : ℝ) (hk : 0 < κ)
    (hi : (b (zin κ L)).valid) (ho : (b (zout κ R)).valid) (c t : Coeff) :
    form (scaled m κ ℓ L R b *ᵥ c) (scaled m κ ℓ L R b *ᵥ t) = form c t := by
  have hn := (Real.rpow_pos_of_pos hk m).ne'
  rw [scaled_apply m ℓ L R hk hi ho,scaled_apply m ℓ L R hk hi ho,normalize_form _ hn,
    scattering,transfer_form (a := fun t => b (zin κ t)) (b := fun t => b (zout κ t))
      (L := L) (R := R) le_rfl hi ho,←normalize_form ℓ hn,normalize_restore ℓ hn,normalize_restore ℓ hn]

lemma minus_edge (m k L : ℝ) (hk : 0 < κ) (hi : (b (zin κ L)).valid) :
    minus m κ (phase k (zin κ L)) L b =
      columns (edge false m (decay m L) (localPair k b (zin κ L))
        (inPair m (decay m L) (jAt m b (zin κ L)) (yAt m b (zin κ L)))) := by
  exact congrArg columns (funext (conjugate_in m _ _ hi (Real.rpow_pos_of_pos hk m).ne'
    (Real.rpow_pos_of_pos (zin_pos hk L) m).ne' (zin_pow hk m L)))

lemma plus_edge (m ℓ R : ℝ) (hk : 0 < κ) (ho : (b (zout κ R)).valid) :
    plus m κ ℓ R b =
      columns (edge true m (decay m R) (shift ℓ (b (zout κ R)).zero)
        (outPair m (decay m R) (jAt m b (zout κ R)) (yAt m b (zout κ R)))) := by
  exact congrArg columns (funext (conjugate_out m _ _ ho (Real.rpow_pos_of_pos hk m).ne'
    (Real.rpow_pos_of_pos (zout_pos hk R) m).ne' (zout_pow hk m R)))

end Transition.Crossover
