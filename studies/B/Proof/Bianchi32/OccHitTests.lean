module
public import Bianchi32.OccHitNet
public import Bianchi32.OccCuspTerminal

@[expose] public section
noncomputable section
namespace Bianchi32.Occ.Hit
open BianchiZero BianchiPast BianchiAttractor Set Filter
open scoped Real

/-! The angular tests are made at exact chamber entries. At the nearby
grid point the true velocity is close to the entry velocity, and all
three exponentials remain small. -/

variable {q : State} {a L C t : ℝ} {d : Data}

def arg (q : State) : ℝ :=
  if 0 < yy q then LogVol.angle q else -LogVol.angle q

theorem arg_bound (q : State) : |arg q| ≤ π := by
  unfold arg
  split <;> simpa using angle_bound q

private theorem angular_error (hq : Sector q) (hl : Free.Above L (walls q))
    (ha : Free.tiny L ≤ a) :
    |Real.sin (arg q) + q 0/2| ≤ 3*a ∧ |√3*Real.cos (arg q) - zz q| ≤ 4*a := by
  let z := Complex.mk (zz q/√3) (ss q)
  have he : ‖z‖^2 = (zz q)^2/3 + (ss q)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [z,←sq,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  obtain ⟨hm,hu,_⟩ := Free.small hq hl
  have hh := sphere hq.1 hq.2.1
  have hr : ‖z‖ ≤ 1 := by
    nlinarith only [he,hh,Bsq_pos hq.2.1,sq_nonneg (q 2),norm_nonneg z]
  have hr' : 1-‖z‖ ≤ 2*a := by
    nlinarith only [he,hh,hm,hu,ha,mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hr)]
  have hs : ‖z‖ * Real.sin (arg q) = Free.signedS q := by
    have hu : ‖z‖ * Real.sin (LogVol.angle q) = ss q := Complex.norm_mul_sin_arg z
    have hy : 0 < yy q ↔ 0 < q 3 := by
      rw [yy,Real.arsinh_pos_iff,div_pos_iff_of_pos_right hq.2.1]
    simp only [arg,hy,Free.signedS]
    split <;> simp [hu]
  have hc : ‖z‖ * Real.cos (arg q) * √3 = zz q := by
    have hu : ‖z‖ * Real.cos (LogVol.angle q) = zz q/√3 := Complex.norm_mul_cos_arg z
    have h := (eq_div_iff (show √3 ≠ 0 by positivity)).mp hu
    unfold arg
    split <;> simpa using h
  have h₁ : |(1-‖z‖)*Real.sin (arg q)| ≤ 2*a := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hr)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hr) (Real.abs_sin_le_one _)).trans hr'
  have h₂ : |(1-‖z‖)*Real.cos (arg q)*√3| ≤ 4*a := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr),abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sub_nonneg.mpr hr) (Real.abs_cos_le_one _)) (Real.sqrt_nonneg _))
    apply le_trans (mul_le_mul_of_nonneg_left (show √3 ≤ 2 by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]) (sub_nonneg.mpr hr))
    linarith
  obtain ⟨h₃,h₄⟩ := abs_le.mp (Free.signedS_close hq hl)
  rw [abs_le] at h₁ h₂
  rw [abs_le,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hs,hc,h₁,h₂,h₃,h₄,ha]

theorem test_error (hq : Sector q) (hl : Free.Above L (walls q))
    (ha : Free.tiny L ≤ a) (i : Check) :
    |i.value (arg q) - i.eval q| ≤ 20*a := by
  obtain ⟨hs,hc⟩ := angular_error hq hl ha
  have hp := (Free.tiny_pos _).trans_le ha
  rw [abs_le] at hs hc ⊢
  unfold zz at hc
  cases i with
  | speed j =>
    cases j <;> simp only [Check.value,Check.coeff,Check.eval,coord,Free.vel,ray] <;>
      constructor <;> linarith
  | first =>
    simp only [Check.value,Check.coeff,Check.eval]
    constructor <;> linarith
  | regular =>
    simp only [Check.value,Check.coeff,Check.eval]
    constructor <;> linarith

theorem test_change (ht : 0 ≤ t) (hf : Free.Within d L t) (i : Check) :
    |i.eval (orbit d.val t) - i.eval (orbit d.val 0)| ≤ 48 * Free.tiny L * t := by
  have h := Free.vel_error ht hf .curvature
  rw [abs_le] at h
  simp only [Free.vel,ray,coord] at h
  cases i with
  | speed j => exact Free.vel_error ht hf j
  | first =>
    simp only [Check.eval,abs_le]
    constructor <;> linarith
  | regular =>
    simp only [Check.eval,abs_le]
    constructor <;> linarith

theorem test_nearby (ht : 0 ≤ t) (ht' : t ≤ 3*C) (hc : 1 ≤ C)
    (hf : Free.Within d L t) (ha : Free.tiny L ≤ a)
    {i : Check} (hi : |i.eval (orbit d.val 0)| ≤ a) :
    |i.value (arg (orbit d.val t))| ≤ 165 * C * a := by
  have hp := (Free.tiny_pos _).trans_le ha
  have he := test_error (Free.sector d t) (hf _ ⟨ht,le_rfl⟩) ha i
  have hd := test_change ht hf i
  have hh : 48*Free.tiny L*t ≤ 144*C*a := by
    linarith only [mul_le_mul_of_nonneg_right ha ht,mul_le_mul_of_nonneg_left ht' hp.le]
  rw [abs_le] at hi he hd ⊢
  constructor <;> linarith only [hi,he,hd,hh,mul_le_mul_of_nonneg_right hc hp.le]

end Bianchi32.Occ.Hit
