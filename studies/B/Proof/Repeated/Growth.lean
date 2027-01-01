module
public import Repeated.Late
public import Repeated.Direction
public import Repeated.Sharp

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

/-! # Growth of a single input in real dimension eight -/

variable {x : Data} {T : ℕ → ℝ} {q : State} {P : ℕ → Mat}

def Grows (T : ℕ → ℝ) (y : ℕ → ℝ) : Prop :=
  Tendsto y atTop atTop ∧ ∃ c : ℝ, 0 < c ∧
    ∀ p : ℝ, 1/8 < p → ∀ᶠ j in atTop, c * (T j)^2 ≤ (j:ℝ)^(4*p) * (y j)^4

theorem Expands.lower (h : Expands x T P) (r : Returns x T q) :
    (∀ᶠ j : ℕ in atTop, Real.exp (j:ℝ) ≤ ‖(P j).det‖) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * (T j)^2 ≤ ‖(P j).det‖ := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨a,ha,ha'⟩ := r.growth
  constructor
  · have he := (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (1/c))
    filter_upwards [h,he] with j hj hj'
    have hz := (div_le_iff₀' hc).mp (show 1/c ≤ Real.exp (j:ℝ) from hj')
    refine le_trans ?_ hj
    rw [two_mul, Real.exp_add, ← mul_assoc]
    have hb := Real.exp_le_exp.mpr (r.index j)
    exact le_mul_of_one_le_left (Real.exp_pos _).le hz |>.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hb hc.le) hb (Real.exp_pos _).le
        (mul_nonneg hc.le (Real.exp_pos _).le))
  · refine ⟨c*a^2, by positivity, ?_⟩
    filter_upwards [h,r.late.eventually (eventually_ge_atTop 0)] with j hj hj'
    rw [mul_assoc, ← mul_pow]
    rw [two_mul, Real.exp_add, ← sq] at hj
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le hj') (ha' j) 2)
      hc.le).trans hj

theorem Expands.typical (h : Expands x T P) (r : Returns x T q) :
    ∀ᵐ v : Wave ∂volume, Grows T (fun j => ‖(P j).mulVec v‖) := by
  obtain ⟨hl,c,hc,hj⟩ := h.lower r
  have hp := hl.mono fun _ he => (Real.exp_pos _).trans_le he
  filter_upwards [ae_tendsto_mulVec hl, ae_all_fourth_pow hp] with v hv hb
  refine ⟨hv,c,hc,fun p h₈ => ?_⟩
  filter_upwards [hj, hb p h₈] with j h₁ h₂
  exact h₁.trans h₂

/-- On one common subsequence a fixed channel has no index loss.
The exceptional complex hyperplane may depend on the sequence. -/
theorem Expands.channel (h : Expands x T P) (r : Returns x T q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (i : Fin 4) (L : Wave →ₗ[ℂ] ℂ), L ≠ 0 ∧
      ∀ v, L v ≠ 0 →
        Tendsto (fun n => ‖(P (φ n)).mulVec v i‖) atTop atTop ∧
        ∃ c : ℝ, 0 < c ∧
          ∀ᶠ n in atTop, c * (T (φ n))^2 ≤ ‖(P (φ n)).mulVec v i‖ ^ 4 := by
  obtain ⟨hl,c,hc,hj⟩ := h.lower r
  have hh : Tendsto (fun j => ‖(P j).det‖) atTop atTop :=
    tendsto_atTop_mono' atTop hl (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨φ,hφ,i,L,hL,hw⟩ := direction_row P hh
  refine ⟨φ,hφ,i,L,hL,fun v hv => ?_⟩
  obtain ⟨ht,d,hd,hd'⟩ := hw v hv
  refine ⟨ht,d*c,mul_pos hd hc,?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually hj,hd'] with j h₁ h₂
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₁ hd.le).trans h₂

end Repeated
