module
public import Bianchi32.GrowthTiny

@[expose] public section
noncomputable section
namespace Bianchi32.Growth
open BianchiZero BianchiPast BianchiAttractor Set Filter

variable {q : State} {f : ℝ → State} {t : ℝ}

/-! A differentiable correction to the support. Near the saddle U behaves
as a hyperbolic direction cosine, with U' ≈ 4 E (1-U²). The logarithmic
energy contributes the complementary term 4 E U². -/

def U (q : State) := A q / B q
def dU (q : State) := (dA q - U q * dB q) / B q
def dM (t : ℝ) (q : State) := 10 * (ee q - 4 * (t * ee q) * A q) / (100+t*ee q)
def F (K t : ℝ) (q : State) :=
  ee q * (U q * (Real.log (B q) + M K t q) - M K t q - 4)
def dF (K t : ℝ) (q : State) :=
  -4 * ee q * A q * (U q * (Real.log (B q) + M K t q) - M K t q - 4) +
  ee q * (dU q * (Real.log (B q) + M K t q) +
    U q * (dB q / B q) + (U q - 1) * dM t q)

lemma derivU (h : Path f) (ha : 0 < f t 5) (hb : 0 < B (f t)) :
    HasDerivAt (fun s => U (f s)) (dU (f t)) t := by
  convert! ((derivA h ha).div (derivB h ha) hb.ne') using 1
  simp [dU,U]
  field_simp

lemma derivM (K : ℝ) (h : Path f) (ha : ∀ t, 0 < f t 5) (ht : 0 ≤ t) :
    HasDerivAt (fun s => M K s (f s)) (dM t (f t)) t := by
  have ht' : 0 < 100+t*ee (f t) := by linarith [mul_nonneg ht (e_nonneg (ha t))]
  have h1 := (((hasDerivAt_id' t).mul (derivE h ha t)).const_add 100).log ht'.ne'
  convert! (h1.const_mul 10).const_add K using 1
  simp [dM]
  ring

lemma derivF (K : ℝ) (h : Path f) (ha : ∀ t, 0 < f t 5)
    (ht : 0 ≤ t) (hb : 0 < B (f t)) :
    HasDerivAt (fun s => F K s (f s)) (dF K t (f t)) t := by
  have hM := derivM K h ha ht
  have hW := ((derivB h (ha t)).log hb.ne').add hM
  have hV := (((derivU h (ha t) hb).mul hW).sub hM).sub_const 4
  convert! (derivE h ha t).mul hV using 1
  simp only [dF,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  ring

lemma U_abs (hb : 0 < B q) : |U q| ≤ 1 := by
  rw [U,abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul]
  exact A_le q

lemma W_le (hs : q ∈ space) (ha : 0 < q 5) (hb : 0 < B q) :
    Real.log (B q) ≤ 4 := by
  linarith only [Real.log_le_sub_one_of_pos hb,B_le hs ha]

lemma F_nonpos {K : ℝ} (hs : q ∈ space) (ha : 0 < q 5) (hb : 0 < B q)
    (hw : 1 ≤ Real.log (B q) + M K t q) : F K t q ≤ 0 := by
  refine mul_nonpos_of_nonneg_of_nonpos (e_nonneg ha) ?_
  have hw' : 0 ≤ Real.log (B q) + M K t q := by linarith
  linarith only [W_le hs ha hb,mul_le_mul_of_nonneg_right (abs_le.mp (U_abs hb)).2 hw']

lemma dM_le (ha : 0 < q 5) (ht : 0 ≤ t) : dM t q ≤ 1/10 + 40*B q := by
  have ht' := mul_nonneg ht (e_nonneg ha)
  rw [dM,div_le_iff₀ (by linarith : 0 < 100+t*ee q)]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (A_le q)).1 ht',
    ht',B_nonneg q,e_le ha]

lemma dlogB_err (hb : 0 < B q) :
    |dB q / B q - 4*ee q*U q| ≤ 20 * cost q := by
  rw [U,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hb]
  exact (div_le_iff₀ hb).mpr (dB_err q)

lemma dU_ge (hb : 0 < B q) :
    4 * ee q * (1-U q^2) - 40 * cost q ≤ dU q := by
  have he : |U q * (dB q / B q - 4*ee q*U q)| ≤ 20 * cost q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (U_abs hb)).trans (dlogB_err hb)
  have he' : |dA q / B q - 4*ee q| ≤ 20 * cost q := by
    rw [div_sub' hb.ne',mul_comm (B q),abs_div,abs_of_pos hb]
    exact (div_le_iff₀ hb).mpr (dA_err q)
  rw [dU,sub_div,mul_div_assoc]
  linarith only [(abs_le.mp he).2,(abs_le.mp he').1]

end Bianchi32.Growth

