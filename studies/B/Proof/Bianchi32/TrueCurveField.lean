module
public import Bianchi32.FreeField
public import Bianchi32.FlightBase

@[expose] public section
noncomputable section
namespace Bianchi32.TrueCurve
open BianchiZero BianchiAttractor Set Filter Free Chamber
open BianchiPast (Path Sector)
open scoped Topology

/-! Estimates along exact curvature passages, in the original polynomial
coordinates. The denominator of the secant slope is at least two on the
entire constraint surface, even when either signed component changes sign. -/

def passive (q : State) : ℝ := q 2 ^ 2 + Bsq q
def slope (x z : ℝ) : ℝ := (z-2)/(x+4)
def rate (q : State) : ℝ :=
  ((6*q 2^2 + q 5^2)*(q 0+4) + (q 1-2)*(6*q 3^2 + 8*q 5^2))/(q 0+4)^2

variable {q : State} {f : ℝ → State} {t : ℝ}

theorem passive_nonneg (q : State) : 0 ≤ passive q := by
  unfold passive Bsq
  positivity

theorem passive_bound (hs : Sector q) {L : ℝ} (hm : L ≤ mm q) (hu : L ≤ uu q) :
    passive q ≤ 2 * tiny L := by
  rw [passive, (exact_potentials hs).1, (exact_potentials hs).2.1, two_mul]
  exact add_le_add (tiny_anti hm) (tiny_anti hu)

theorem slope_deriv (hf : Path f) (t : ℝ) :
    HasDerivAt (fun s => slope (f s 0) (f s 1)) (rate (f t)) t := by
  have hx := (abs_le.mp (BianchiPast.coord _ (hf.stays t) 0)).1
  convert! ((hf.at_i t 1).sub_const 2).div ((hf.at_i t 0).add_const 4)
      (by linarith : f t 0 + 4 ≠ 0) using 1
  simp [rate, field, radial]
  ring

theorem rate_bound (hs : q ∈ space) : |rate q| ≤ 10 * passive q := by
  have hx := abs_le.mp (BianchiPast.coord _ hs 0)
  have hz := abs_le.mp (BianchiPast.coord _ hs 1)
  have hr : 0 ≤ 6*q 2^2 + q 5^2 := by positivity
  have hb : 0 ≤ 6*q 3^2 + 8*q 5^2 := by positivity
  have h1 := mul_nonneg hr (by linarith : 0 ≤ q 0 + 4)
  have h2 := mul_le_mul_of_nonneg_left (show q 0+4 ≤ 6 by linarith) hr
  have h3 := mul_le_mul_of_nonneg_right (show -4 ≤ q 1-2 by linarith) hb
  have h4 := mul_nonpos_of_nonpos_of_nonneg (by linarith : q 1-2 ≤ 0) hb
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (show (2:ℝ) ≤ q 0+4 by linarith) 2) (passive_nonneg q)
  have hd : 0 < (q 0 + 4)^2 := by
    have : 0 < q 0 + 4 := by linarith
    positivity
  rw [rate,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_le]
  unfold passive Bsq at hp ⊢
  constructor <;> linarith only [h1,h2,h3,h4,hp,sq_nonneg (q 2),sq_nonneg (q 3),sq_nonneg (q 5)]

theorem x_rate (hs : q ∈ space) : 4*q 4^2 - 8*passive q ≤ field q 0 := by
  have hx := (abs_le.mp (BianchiPast.coord _ hs 0)).1
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ radial q by unfold radial; positivity)
  simp [field,passive,Bsq,radial] at h ⊢
  linarith only [h,sq_nonneg (q 2),sq_nonneg (q 3),sq_nonneg (q 5)]

theorem wall_control (hs : Sector q) : q 0^2 * ee q ≤ 4*q 4^2 := by
  have h := hs.1.2
  unfold codazzi at h
  have h' : (q 0 * q 5)^2 = (-2*q 3*q 4)^2 := by
    exact congrArg (fun x : ℝ => x^2) (show q 0*q 5 = -2*q 3*q 4 by linarith)
  rw [ee,←mul_div_assoc,div_le_iff₀ (Bsq_pos hs.2.1)]
  unfold Bsq
  linarith only [h',sq_nonneg (q 4*q 5)]

theorem n_bound (hs : Sector q) : q 4 ^ 2 ≤ tiny (vv q) := by
  rw [←(exact_potentials hs).2.2.1, ←s_norm hs.2.1]
  have hb : ss q^2 ≤ 1 := by
    linarith only [sphere hs.1 hs.2.1,sq_nonneg (zz q),sq_nonneg (q 2),Bsq_pos hs.2.1]
  exact mul_le_of_le_one_left (div_nonneg (sq_nonneg _) (Bsq_pos hs.2.1).le) hb

end Bianchi32.TrueCurve
