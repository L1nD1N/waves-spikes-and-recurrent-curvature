module
public import Transition.ShearOut

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open scoped Matrix

/-! The two-ended transfer in matrix form. Nondegeneracy of the
coefficient form alone gives linearity and invertibility at finite cuts. -/

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
def basis (j : Fin 4) : Coeff := Pi.single j 1
def columns (f : Coeff → Coeff) : Mat := Matrix.of fun i j => f (basis j) i

lemma columns_id : columns id = 1 := by
  ext i j
  simp [columns,basis,Pi.single_apply,Matrix.one_apply]

lemma form_ext {c t : Coeff} (h : ∀ w, form c w = form t w) : c = t := by
  have h0 := h (basis 1)
  have h1 := h (basis 0)
  have h2 := h (basis 3)
  have h3 := h (basis 2)
  simp [form,basis] at h0 h1 h2 h3
  ext i
  fin_cases i <;> assumption

lemma form_flip (c t : Coeff) : form c t = -form t c := by unfold form; ring

lemma form_columns (f : Coeff → Coeff) (c t : Coeff) :
    form (columns f *ᵥ c) t = ∑ j, form (f (basis j)) t * c j := by
  simp [form,columns,Matrix.mulVec,dotProduct,Fin.sum_univ_four]
  ring

variable {f : Coeff → Coeff}

lemma form_mixed (hf : ∀ c t, form (f c) (f t) = form c t) (c t : Coeff) :
    form (columns f *ᵥ c) (f t) = form c t := by
  have hi := form_columns id c t
  rw [columns_id, Matrix.one_mulVec] at hi
  simp only [form_columns,hf]
  exact hi.symm

lemma form_matrix (hf : ∀ c t, form (f c) (f t) = form c t) (c t : Coeff) :
    form (columns f *ᵥ c) (columns f *ᵥ t) = form c t := by
  rw [form_columns]
  have hi := form_columns id c t
  rw [columns_id, Matrix.one_mulVec] at hi
  rw [hi]
  apply Finset.sum_congr rfl
  intro j _
  rw [form_flip,form_mixed hf,←form_flip]
  rfl

lemma columns_unit (hf : ∀ c t, form (f c) (f t) = form c t) : IsUnit (columns f) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro c t e
  apply form_ext
  intro w
  rw [← form_matrix hf c w, e, form_matrix hf]

lemma columns_mulVec (hf : ∀ c t, form (f c) (f t) = form c t) (c : Coeff) :
    columns f *ᵥ c = f c := by
  apply form_ext
  intro w
  obtain ⟨t,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (columns_unit hf) w
  rw [form_matrix hf, form_flip (f c), form_mixed hf, ←form_flip]

lemma columns_limit {F : ℝ → Coeff → Coeff}
    (h : ∀ c, Tendsto (fun t => F t c) atTop (𝓝 (f c))) :
    Tendsto (fun t => columns (F t)) atTop (𝓝 (columns f)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (h (basis j)) i

def E (out : Bool) (m χ h : ℝ) (b : Frame) : Mat :=
  columns (endpoint out m χ h b)

theorem E_mulVec {b : Frame} (hb : b.valid) {χ : ℝ} (hχ : 0 ≤ χ) (out : Bool)
    (m h : ℝ) (c : Coeff) : E out m χ h b *ᵥ c = endpoint out m χ h b c :=
  columns_mulVec (endpoint_form hb hχ out m h) _

theorem E_det_unit {b : Frame} (hb : b.valid) {χ : ℝ} (hχ : 0 ≤ χ) (out : Bool)
    (m h : ℝ) : IsUnit (E out m χ h b).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (columns_unit (endpoint_form hb hχ out m h))

variable {m χ κ C : ℝ} {a b : ℝ → Frame}

/-- The incoming frame a is sampled at time -L and the outgoing frame
b at time R. Their arguments in this definition are L and R. -/
def transfer (m χ : ℝ) (a b : ℝ → Frame) (L R : ℝ) : Mat :=
  E true m χ (decay m R) (b R) * (E false m χ (decay m L) (a L))⁻¹

theorem transfer_endpoint (hχ : 0 ≤ χ) {L R : ℝ} (ha : (a L).valid) (hb : (b R).valid)
    (c : Coeff) : transfer m χ a b L R *ᵥ endpoint false m χ (decay m L) (a L) c =
      endpoint true m χ (decay m R) (b R) c := by
  rw [←E_mulVec ha hχ, ←E_mulVec hb hχ, transfer, Matrix.mulVec_mulVec, mul_assoc,
    Matrix.nonsing_inv_mul _ (E_det_unit ha hχ _ _ _), mul_one]

theorem endpoint_surjective {u : Frame} (hu : u.valid) (hχ : 0 ≤ χ)
    (out : Bool) (m h : ℝ) : Function.Surjective (endpoint out m χ h u) := by
  intro t
  refine ⟨(E out m χ h u)⁻¹ *ᵥ t, ?_⟩
  rw [←E_mulVec hu hχ,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (E_det_unit hu hχ _ _ _),
    Matrix.one_mulVec]

theorem transfer_form (hχ : 0 ≤ χ) {L R : ℝ} (ha : (a L).valid) (hb : (b R).valid)
    (c t : Coeff) : form (transfer m χ a b L R *ᵥ c) (transfer m χ a b L R *ᵥ t) = form c t := by
  obtain ⟨u,rfl⟩ := endpoint_surjective ha hχ false m (decay m L) c
  obtain ⟨v,rfl⟩ := endpoint_surjective ha hχ false m (decay m L) t
  rw [transfer_endpoint hχ ha hb,transfer_endpoint hχ ha hb,
    endpoint_form hb hχ,endpoint_form ha hχ]

theorem E_incoming_limit (hm : 0 < m) (hk : 0 < κ) (χ : ℝ) (ha : Incoming κ a) :
    Tendsto (fun t => E false m χ (decay m t) (a t)) atTop (𝓝 1) := by
  rw [←columns_id]
  exact columns_limit (incoming_limit hm hk χ ha)

theorem E_outgoing_limit (hm : 0 < m) (hχ : 0 ≤ χ) (hb : Outgoing m C b) :
    Tendsto (fun t => E true m χ (decay m t) (b t)) atTop
      (𝓝 (columns (shear (2*C) (π*m*C^2)))) :=
  columns_limit (outgoing_limit hm hχ hb)

/-- Independent double limit, with no restriction on the ratio L/R. -/
theorem transfer_limit (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (ha : Incoming κ a) (hb : Outgoing m C b) :
    Tendsto (fun p : ℝ × ℝ => transfer m χ a b p.1 p.2) atTop
      (𝓝 (columns (shear (2*C) (π*m*C^2)))) := by
  have hL : Tendsto (fun p : ℝ × ℝ => p.1) atTop atTop :=
    tendsto_atTop.mpr fun t => (eventually_ge_atTop (t,t)).mono (fun _ h => h.1)
  have hR : Tendsto (fun p : ℝ × ℝ => p.2) atTop atTop :=
    tendsto_atTop.mpr fun t => (eventually_ge_atTop (t,t)).mono (fun _ h => h.2)
  have hi : ContinuousAt Inv.inv (1:Mat) := by
    refine continuousAt_matrix_inv _ ?_
    rw [Matrix.det_one,show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ one_ne_zero
  have hl := hi.tendsto.comp ((E_incoming_limit hm hk χ ha).comp hL)
  have hr := (E_outgoing_limit hm hχ hb).comp hR
  simpa only [inv_one,mul_one,transfer,Function.comp_def] using hr.mul hl

theorem transfer_coeff_limit (hm : 0 < m) (hk : 0 < κ) (hχ : 0 ≤ χ)
    (ha : Incoming κ a) (hb : Outgoing m C b) (c : Coeff) :
    Tendsto (fun p : ℝ × ℝ => transfer m χ a b p.1 p.2 *ᵥ c) atTop
      (𝓝 (shear (2*C) (π*m*C^2) c)) := by
  have hc : Continuous (fun M : Mat => M *ᵥ c) :=
    continuous_id.matrix_mulVec continuous_const
  rw [←columns_mulVec (shear_form _ _)]
  exact (hc.tendsto _).comp (transfer_limit hm hk hχ ha hb)

end Transition.Shear
