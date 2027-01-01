module
public import Bianchi32.GrowthEnergy

@[expose] public section
noncomputable section
namespace Bianchi32.Growth
open BianchiZero BianchiPast BianchiAttractor Set Filter

variable {q : State} {f : ℝ → State} {t : ℝ}

/-! The integer-time lower bound on |y| supplies an everywhere positive
saddle energy. Only the time in the curvature layer, measured here by t E,
is needed in its logarithmic lower bound. -/

def M (K t : ℝ) (q : State) := K + 10 * Real.log (100+t*ee q)

lemma M_ge {K : ℝ} (ha : 0 < q 5) (ht : 0 ≤ t) : K ≤ M K t q := by
  have he := mul_nonneg ht (e_nonneg ha)
  have := Real.log_nonneg (show 1 ≤ 100+t*ee q by linarith)
  unfold M
  linarith

lemma mono_of_rate {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ s ∈ Icc a b, ∃ d : ℝ, HasDerivAt g d s ∧ 0 ≤ d) :
    g a ≤ g b := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (show ContinuousOn g (Icc a b) from fun s hs =>
      (hd s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun s hs => by
      obtain ⟨d,h,h'⟩ := hd s (interior_subset hs)
      rwa [h.deriv])
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma B_growth (h : Path f) (ha : ∀ t, 0 < f t 5) {s t : ℝ} (hst : s ≤ t) :
    B (f t) ≤ Real.exp (24*(t-s)) * B (f s) := by
  have hm : -(Real.exp (-24*s) * B (f s)) ≤ -(Real.exp (-24*t) * B (f t)) := by
    refine mono_of_rate (g := fun u => -(Real.exp (-24*u) * B (f u))) hst ?_
    intro u _
    refine ⟨_, ((((hasDerivAt_id' u).const_mul (-24)).exp).mul (derivB h (ha u))).neg, ?_⟩
    simp only [mul_one]
    linarith only [mul_le_mul_of_nonneg_left (dB_le (h.stays u) (ha u)) (Real.exp_pos (-24*u)).le]
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-24*t))
  rw [← mul_assoc,← Real.exp_add,show -24*t+24*(t-s)=-24*s by ring]
  exact neg_le_neg_iff.mp hm

lemma y_le (q : State) : |yy q| ≤ |q 3 / q 5| := by
  have he : Real.sinh (yy q) = q 3 / q 5 := Real.sinh_arsinh _
  rcases le_total 0 (yy q) with h | h
  · rw [abs_of_nonneg h]
    exact ((Real.self_le_sinh_iff.mpr h).trans_eq he).trans (le_abs_self _)
  · rw [abs_of_nonpos h]
    exact (neg_le_neg (he.symm.trans_le (Real.sinh_le_self_iff.mpr h))).trans (neg_le_abs _)

lemma tiny_B (ha : 0 < q 5) {x : ℝ} (hx : 1 ≤ x) (ht : (x^5)⁻¹ ≤ |yy q|) :
    1 ≤ 4 * B q * x^10 := by
  have ha' := amp_pos ha
  have hx' : 0 < x := by linarith
  have ht' : 1 ≤ |q 3 / q 5| * x^5 := (inv_le_iff_one_le_mul₀ (by positivity)).mp
    (ht.trans (y_le q))
  have hs := pow_le_pow_left₀ zero_le_one ht' 2
  rw [one_pow,mul_comm |q 3 / q 5|,mul_pow,← pow_mul,sq_abs] at hs
  have he : (q 3 / q 5)^2 * ee q = hh q^2 := by
    rw [ee,hh,div_pow,div_pow,amp_sq]
    field_simp
  have h1 : ee q ≤ x^10 * hh q^2 := by
    have := mul_le_mul_of_nonneg_right hs (e_nonneg ha)
    rwa [one_mul,mul_assoc,he] at this
  have hp : hh q^2 ≤ x^10 * hh q^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hx)
  linarith only [hsq ha, h1, hp, mul_le_mul_of_nonneg_left (hh_le q)
    (show 0 ≤ x^10 by positivity)]

lemma B_floor (h : Path f) (ha : ∀ t, 0 < f t 5)
    (htiny : ∀ᶠ j : ℕ in atTop, (((2:ℝ)+j)^5)⁻¹ ≤ |yy (f j)|) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ t : ℝ, 0 ≤ t →
      0 < B (f t) ∧ 1 ≤ Real.log (B (f t)) + M K t (f t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 htiny
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hln := Real.log_nonneg (show 1 ≤ (N:ℝ)+3 by linarith)
  have hl4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  let K := 1 + Real.log 4 + 24*((N:ℝ)+1) + 10 * Real.log (N+3)
  refine ⟨K,by unfold K; linarith,?_⟩
  intro t ht
  let j := N + ⌈t⌉₊
  have hj : (j:ℝ) = N + (⌈t⌉₊:ℝ) := by unfold j; push_cast; rfl
  have hj₁ : t ≤ (j:ℝ) := by linarith only [hj,Nat.le_ceil t,hn]
  have hj₂ : (j:ℝ) ≤ N+t+1 := by linarith only [hj,Nat.ceil_lt_add_one ht]
  have hj₃ : N ≤ j := Nat.le_add_right _ _
  have hx : 1 ≤ (2:ℝ)+j := by linarith only [hj₁,ht]
  have hi := tiny_B (ha j) hx (hN j hj₃)
  have hu : 1 ≤ 4 * (Real.exp (24*((j:ℝ)-t)) * B (f t)) * (2+j:ℝ)^10 := by
    refine hi.trans ?_
    gcongr
    exact B_growth h ha hj₁
  have hb : 0 < B (f t) := by
    refine (B_nonneg _).lt_of_ne ?_
    intro he
    rw [← he] at hu
    norm_num at hu
  refine ⟨hb,?_⟩
  rcases le_total (ee (f t)) (1/2) with he|he
  · have hl := Real.log_nonneg (show 1 ≤ 4 * B (f t) by
      linarith only [he,hsq (ha t),hh_le (f t)])
    rw [Real.log_mul (by norm_num) hb.ne'] at hl
    have hm : K ≤ M K t (f t) := M_ge (ha t) ht
    unfold K at hm
    linarith
  · have hu' := Real.log_nonneg hu
    have hp : 0 < (2:ℝ)+j := by linarith
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) hb.ne',
      Real.log_exp,Real.log_pow] at hu'
    have hte := mul_nonneg ht (e_nonneg (ha t))
    have ht' : 0 < 100+t*ee (f t) := by linarith
    have hx' : (2:ℝ)+j ≤ (N+3)*(100+t*ee (f t)) := by
      linarith only [hj₂,mul_nonneg hn hte,mul_le_mul_of_nonneg_left he ht,hn,ht]
    have hl := Real.log_le_log hp hx'
    rw [Real.log_mul (by positivity) ht'.ne'] at hl
    unfold M K
    norm_num at hu'
    linarith only [hu',hl,hj₂]

end Bianchi32.Growth

