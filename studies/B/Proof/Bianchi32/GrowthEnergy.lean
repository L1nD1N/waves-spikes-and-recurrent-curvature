module
public import Bianchi32.Support
public import Bianchi32.Residual

@[expose] public section
noncomputable section
namespace Bianchi32.Growth
open BianchiZero BianchiPast BianchiAttractor Set Filter

variable {q : State} {f : ℝ → State} {t : ℝ}

/-! The two quadratic forms diagonalize the H,s saddle at small amplitude.
The angular ratio A/B and log B will give a differentiable time correction. -/

def A (q : State) := (hh q - ss q)^2 - ss q^2
def B (q : State) := (hh q - ss q)^2 + ss q^2
def R (q : State) := 2 * radial q * ss q + 3 * Bsq q * hh q
def dA (q : State) := 4 * ee q * B q - 2 * hh q * R q
def dB (q : State) := 4 * ee q * A q - 2 * (hh q - 2 * ss q) * R q
def P (q : State) := cost q + ee q * hh q^2

lemma derivH (h : Path f) (ha : 0 < f t 5) :
    HasDerivAt (fun s => hh (f s)) (ee (f t)*(2*hh (f t)-4*ss (f t))) t := by
  have hb := amp_pos ha
  have he : ee (f t) * ss (f t) = f t 4 * f t 5 / amp (f t) := by
    rw [ee, ss, ← amp_sq]
    field_simp
  rw [mul_sub,show ee (f t) * (4 * ss (f t)) = 4 * (f t 4 * f t 5 / amp (f t)) by
    rw [← he]; ring]
  convert! ((h.at_i t 3).div (derivAmp h ha) hb.ne') using 1
  simp [hh,field,du]
  field_simp
  ring

lemma derivE (h : Path f) (ha : ∀ s, 0 < f s 5) (t : ℝ) :
    HasDerivAt (fun s => ee (f s)) (-4*ee (f t)*A (f t)) t := by
  have e : (fun s => ee (f s)) = (fun s => 1 - hh (f s)^2) := by
    funext s
    linarith [hsq (ha s)]
  rw [e]
  convert! ((derivH h (ha t)).pow 2).const_sub 1 using 1
  simp [A]
  ring

lemma derivA (h : Path f) (ha : 0 < f t 5) :
    HasDerivAt (fun s => A (f s)) (dA (f t)) t := by
  convert! ((((derivH h ha).sub (derivS h ha)).pow 2).sub ((derivS h ha).pow 2)) using 1
  simp [dA,B,R]
  ring

lemma derivB (h : Path f) (ha : 0 < f t 5) :
    HasDerivAt (fun s => B (f s)) (dB (f t)) t := by
  convert! ((((derivH h ha).sub (derivS h ha)).pow 2).add ((derivS h ha).pow 2)) using 1
  simp [dB,A,R]
  ring

lemma e_nonneg (ha : 0 < q 5) : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le

lemma e_le (ha : 0 < q 5) : ee q ≤ 1 := by linarith [hsq ha,sq_nonneg (hh q)]

lemma c_nonneg (q : State) : 0 ≤ cost q := by unfold cost radial; positivity

lemma c_le (hs : q ∈ space) : cost q ≤ 1 := by
  have hg := hs.1
  unfold gauss at hg
  unfold cost radial
  linarith only [hg, sq_nonneg (q 0 + q 1), sq_nonneg (q 0), sq_nonneg (q 1)]

lemma c_le_P (ha : 0 < q 5) : cost q ≤ P q :=
  le_add_of_nonneg_right (mul_nonneg (e_nonneg ha) (sq_nonneg _))

lemma rho_le (q : State) : radial q ≤ cost q := by
  unfold cost
  linarith only [sq_nonneg (q 2),sq_nonneg (q 3)]

lemma B_nonneg (q : State) : 0 ≤ B q := by unfold B; positivity

lemma A_le (q : State) : |A q| ≤ B q := by
  unfold A B
  exact abs_le.mpr ⟨by linarith [sq_nonneg (hh q - ss q)],by linarith [sq_nonneg (ss q)]⟩

lemma hh_le (q : State) : hh q^2 ≤ 2 * B q := by
  unfold B
  linarith only [sq_nonneg (hh q-2*ss q)]

lemma B_le (hs : q ∈ space) (ha : 0 < q 5) : B q ≤ 5 := by
  have hs' : ss q^2 ≤ 1 := by
    linarith only [sphere hs ha, sq_nonneg (zz q),sq_nonneg (q 2),Bsq_pos ha]
  unfold B
  linarith only [hs',sq_nonneg (hh q+ss q),hsq ha,e_nonneg ha]

lemma eB_le (ha : 0 < q 5) : ee q * B q ≤ 3 * P q := by
  have h : B q ≤ 2 * hh q^2 + 3 * ss q^2 := by
    unfold B
    linarith only [sq_nonneg (hh q + ss q)]
  have he := mul_le_mul_of_nonneg_left h (e_nonneg ha)
  unfold P cost radial
  linarith only [he,s_norm ha,sq_nonneg (q 2),sq_nonneg (q 3),sq_nonneg (q 5),
    mul_nonneg (e_nonneg ha) (sq_nonneg (hh q))]

lemma error_le {v : ℝ} (hv : v^2 ≤ 2 * B q) :
    |2*v*R q| ≤ 20 * cost q * B q := by
  have hs : ss q^2 ≤ 2*B q := by unfold B; linarith [sq_nonneg (hh q-ss q),sq_nonneg (ss q)]
  have he {w : ℝ} (hw : w^2 ≤ 2 * B q) : |v*w| ≤ 2*B q :=
    abs_le.mpr ⟨by linarith only [sq_nonneg (v+w),hv,hw],
      by linarith only [sq_nonneg (v-w),hv,hw]⟩
  have hr : 0 ≤ radial q := by unfold radial; positivity
  have hb : 0 ≤ Bsq q := by unfold Bsq; positivity
  have hB : Bsq q ≤ cost q := by
    unfold Bsq cost radial
    linarith only [sq_nonneg (q 2),sq_nonneg (q 4)]
  rw [show 2*v*R q = 4*radial q*(v*ss q) + 6*Bsq q*(v*hh q) by unfold R; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (6*Bsq q),abs_of_nonneg (show 0 ≤ 4*radial q by positivity),
    abs_of_nonneg (show 0 ≤ 6*Bsq q by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (he hs) hr,
    mul_le_mul_of_nonneg_left (he (hh_le q)) hb, mul_le_mul_of_nonneg_right (rho_le q) (B_nonneg q),
    mul_le_mul_of_nonneg_right hB (B_nonneg q)]

lemma dA_err (q : State) : |dA q - 4*ee q*B q| ≤ 20 * cost q * B q := by
  rw [dA,sub_right_comm,sub_self,zero_sub,abs_neg]
  exact error_le (hh_le q)

lemma dB_err (q : State) : |dB q - 4*ee q*A q| ≤ 20 * cost q * B q := by
  rw [dB,sub_right_comm,sub_self,zero_sub,abs_neg]
  apply error_le
  unfold B
  linarith only [sq_nonneg (hh q)]

lemma dB_le (hs : q ∈ space) (ha : 0 < q 5) : dB q ≤ 24 * B q := by
  linarith only [(abs_le.mp (dB_err q)).2,
    mul_le_mul_of_nonneg_left (abs_le.mp (A_le q)).2 (e_nonneg ha),
    mul_le_mul_of_nonneg_right (e_le ha) (B_nonneg q),
    mul_le_mul_of_nonneg_right (c_le hs) (B_nonneg q)]

/-- A nonpositive bounded coordinate primitive. Differentiating its product with
exp(-S/2) absorbs the full cost P. -/
def L (q : State) := q 1 - q 0 + hh q^2 - 40
def dL (q : State) := field q 1 - field q 0 + 4*ee q*A q

lemma L_nonpos (hs : q ∈ space) (ha : 0 < q 5) : L q ≤ -35 := by
  unfold L
  linarith only [(abs_le.mp (BianchiPast.coord q hs 1)).2, (abs_le.mp (BianchiPast.coord q hs 0)).1, hsq ha,e_nonneg ha]

lemma derivL (h : Path f) (ha : 0 < f t 5) :
    HasDerivAt (fun s => L (f s)) (dL (f t)) t := by
  convert! ((((h.at_i t 1).sub (h.at_i t 0)).add ((derivH h ha).pow 2)).sub_const 40) using 1
  simp [dL,A]
  ring

lemma P_le (hs : q ∈ space) (ha : 0 < q 5) : P q ≤ dL q - radial q * L q := by
  have hz : -4 ≤ q 1 - q 0 := by
    linarith only [(abs_le.mp (BianchiPast.coord q hs 1)).1, (abs_le.mp (BianchiPast.coord q hs 0)).2]
  have hr : 0 ≤ radial q := by unfold radial; positivity
  have ha' : 2*ee q*hh q^2-8*q 4^2 ≤ 4*ee q*A q := by
    unfold A
    linarith only [mul_nonneg (e_nonneg ha) (sq_nonneg (hh q-2*ss q)),s_norm ha]
  have hr' := mul_le_mul_of_nonneg_left hz hr
  have hL := mul_le_mul_of_nonneg_left (L_nonpos hs ha) hr
  simp [dL,P,cost,field,radial] at hr' hL ⊢
  linarith only [hL,hr',ha',sq_nonneg (q 2),sq_nonneg (q 3),sq_nonneg (q 4),sq_nonneg (q 5),
    mul_nonneg (e_nonneg ha) (sq_nonneg (hh q))]

end Bianchi32.Growth

