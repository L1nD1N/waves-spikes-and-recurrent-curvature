module
public import Bianchi32.ScatterWindow

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Elementary hyperbolic functions used to control finite differences
of the clock. The derivative of log cosh will also be the comparison
function for the integrated difference of two normal velocities. -/

variable {a b c L : ℝ}

theorem scalar_lip {x x' : ℝ → ℝ} (ha : L ≤ a) (hb : L ≤ b)
    (hx : ∀ s, L ≤ s → HasDerivAt x (x' s) s)
    (hc : ∀ s, L ≤ s → |x' s| ≤ c) :
    |x a - x b| ≤ c * |a-b| := by
  have hh {u v : ℝ} (hu : L ≤ u) (hv : u < v) :
      |x v - x u| ≤ c * |v-u| := by
    have hd : ∀ s ∈ Icc u v, HasDerivAt x (x' s) s := fun s hs => hx s (hu.trans hs.1)
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope x x' hv
      (HasDerivAt.continuousOn hd) (fun s hs => hx s (hu.trans hs.1.le))
    rw [eq_div_iff (sub_pos.mpr hv).ne'] at he
    rw [←he,abs_mul]
    exact mul_le_mul_of_nonneg_right (hc s (hu.trans hs.1.le)) (abs_nonneg _)
  rcases lt_trichotomy a b with h|h|h
  · rw [abs_sub_comm,abs_sub_comm a b]; exact hh ha h
  · subst b; simp
  · exact hh hb h

theorem log_lip (hc : 0 < c) (ha : 1 ≤ c*a) (hb : 1 ≤ c*b) :
    |Real.log a-Real.log b| ≤ c*|a-b| := by
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le ha) hc.le
  have hq := pos_of_mul_pos_right (zero_lt_one.trans_le hb) hc.le
  refine scalar_lip (L := min a b) (min_le_left _ _) (min_le_right _ _)
    (fun s hs => Real.hasDerivAt_log (((lt_min hp hq).trans_le hs).ne')) ?_
  intro s hs
  have hs' := (lt_min hp hq).trans_le hs
  rw [abs_of_pos (by positivity),inv_le_iff_one_le_mul₀ hs']
  rw [min_le_iff] at hs
  rcases hs with h|h
  · exact ha.trans (mul_le_mul_of_nonneg_left h hc.le)
  · exact hb.trans (mul_le_mul_of_nonneg_left h hc.le)

theorem tanh_deriv (x : ℝ) :
    HasDerivAt Real.tanh (1/(Real.cosh x)^2) x := by
  have he : Real.tanh = fun x => Real.sinh x / Real.cosh x :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [he]
  convert! (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos _).ne' using 1
  rw [←pow_two,←pow_two (Real.sinh x),Real.cosh_sq_sub_sinh_sq]

theorem tanh_mono : Monotone Real.tanh := by
  apply monotone_of_deriv_nonneg (fun x => (tanh_deriv x).differentiableAt)
  intro x
  rw [(tanh_deriv x).deriv]
  positivity

theorem tanh_abs (x : ℝ) : |Real.tanh x| ≤ 1 :=
  abs_le.mpr ⟨(Real.neg_one_lt_tanh x).le,(Real.tanh_lt_one x).le⟩

theorem cosh_inv (x : ℝ) : (Real.cosh x)⁻¹ ≤ 2*Real.exp (-x) := by
  rw [inv_le_iff_one_le_mul₀ (Real.cosh_pos _),Real.cosh_eq,Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  nlinarith only [sq_nonneg (Real.exp x)]

theorem tanh_tail (ha : L ≤ a) : |Real.tanh a-1| ≤ 2*tiny L := by
  have hh : 1-Real.tanh a = Real.exp (-a)*(Real.cosh a)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh,←Real.cosh_sub_sinh]
    have := Real.cosh_pos a
    field_simp
  rw [abs_of_neg (sub_neg.mpr (Real.tanh_lt_one a)),neg_sub,hh]
  refine (mul_le_mul_of_nonneg_left (cosh_inv a) (Real.exp_pos _).le).trans ?_
  rw [show Real.exp (-a)*(2*Real.exp (-a)) = 2*tiny a by
    rw [tiny,show -2*a = -a + -a by ring,Real.exp_add]; ring]
  exact mul_le_mul_of_nonneg_left (tiny_anti ha) (by norm_num)

theorem tanh_tail_lip (ha : L ≤ a) (hb : L ≤ b) :
    |Real.tanh a - Real.tanh b| ≤ 4*tiny L*|a-b| := by
  refine scalar_lip ha hb (fun s _ => tanh_deriv s) ?_
  intro s hs
  rw [abs_of_nonneg (by positivity),one_div,←inv_pow]
  refine (pow_le_pow_left₀ (by have := Real.cosh_pos s; positivity) (cosh_inv s) 2).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tiny_anti hs) (by norm_num : (0:ℝ) ≤ 4))
  rw [tiny,show -2*s = -s + -s by ring,Real.exp_add]
  exact le_of_eq (by ring)

def primitive (x : ℝ) := Real.log (Real.cosh x)

theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (Real.tanh x) x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'

theorem primitive_lip (a b : ℝ) :
    |primitive a - primitive b| ≤ |a-b| := by
  simpa only [one_mul] using scalar_lip (min_le_left a b) (min_le_right a b)
    (fun s _ => primitive_deriv s) (fun s _ => tanh_abs s)

end Bianchi32.Scatter
