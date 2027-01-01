module
public import Bianchi32.ScatterHyper

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! The exact phase is arsinh(f / √N). Its derivative is b k up to
remote errors. Subtracting α k₀ logN removes the variable factor b
at the curvature wall without changing the observation time. -/

variable {q p : State} {i : Wall} {d e : Data} {L H M B D t : ℝ}

def phaseError (i : Wall) (q : State) := (ef i q + f i q*el i q)*(k i q)⁻¹
def clockError (i : Wall) (p q : State) :=
  b i q * (k i q-k i p) + phaseError i q - alpha i*k i p*el i q
def clock (d : Data) (i : Wall) (t : ℝ) :=
  phase i (pt d t) - alpha i*k i (pt d 0)*logN i (pt d t) - beta i*k i (pt d 0)*t

theorem amp_sq (i : Wall) (h : Sector q) : ampN i q ^ 2 = N i q :=
  Real.sq_sqrt (N_bounds i h).1

theorem phase_cosh (h : Sector q) (ha : 0 < ampN i q) :
    Real.cosh (phase i q) = k i q / ampN i q := by
  rw [phase,Real.cosh_arsinh]
  have hk : 0 ≤ k i q := Real.sqrt_nonneg _
  rw [←Real.sqrt_sq (show 0 ≤ k i q / ampN i q by positivity)]
  congr 1
  rw [div_pow,div_pow,k_sq i h,g,amp_sq i h]
  have hp := Real.sqrt_pos.mp ha
  field_simp
  ring

theorem phase_velocity (h : Sector q) (ha : 0 < ampN i q) (hk : 0 < k i q) :
    f i q = k i q * Real.tanh (phase i q) := by
  rw [Real.tanh_eq_sinh_div_cosh,phase_cosh h ha,phase,Real.sinh_arsinh]
  field_simp

theorem phase_primitive (h : Sector q) (ha : 0 < ampN i q) (hk : 0 < k i q) :
    logN i q = primitive (phase i q) - Real.log (k i q) := by
  rw [primitive,phase_cosh h ha,Real.log_div hk.ne' ha.ne',logN]
  ring

theorem logN_factor (h : Sector q) (hf : 0 < factor i q) :
    logN i q = coord i (walls q) - Real.log (factor i q)/2 := by
  have hp := tiny_pos (coord i (walls q))
  rw [logN,ampN,potential i h,Real.log_sqrt (by positivity),
    Real.log_mul hf.ne' hp.ne',tiny,Real.log_exp]
  ring

namespace Window

variable (w : Window d i L H M B)
include w

theorem radius_pos (ht : t ∈ Icc 0 M) (hi : i = .curvature) : 0 < radius (pt d t) :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (w.radius_lower ht hi)) (sq_nonneg _)

theorem factor_lower (ht : t ∈ Icc 0 M) : 1 ≤ 3*B^2 * factor i (pt d t) := by
  have hp := w.toScale.pos
  have hh := one_le_pow₀ w.inverse (n := 2)
  cases i with
  | frame1 | frame3 => simp only [factor]; linarith
  | curvature =>
    have hw := width_pos (sector d t)
    have hwu := (widths (sector d t)).2
    have hr := w.radius_lower ht rfl
    rw [factor]
    field_simp
    linarith only [hr,pow_le_pow_left₀ hw.le hwu 2]

theorem factor_strict (ht : t ∈ Icc 0 M) : 0 < factor i (pt d t) :=
  factor_pos (sector d t) (w.radius_pos ht)

theorem N_pos (ht : t ∈ Icc 0 M) : 0 < N i (pt d t) := by
  rw [potential i (sector d t)]
  exact mul_pos (w.factor_strict ht) (tiny_pos _)

theorem amp_pos (ht : t ∈ Icc 0 M) : 0 < ampN i (pt d t) := Real.sqrt_pos.mpr (w.N_pos ht)

theorem initial_phase :
    phase i (pt d 0) = -logN i (pt d 0) - Real.log (k i (pt d 0)-f i (pt d 0)) := by
  have ha := w.amp_pos w.start
  have hk := w.k_pos w.start
  have hf := w.incident_neg
  have he := Real.cosh_sub_sinh (phase i (pt d 0))
  rw [phase_cosh (sector d 0) ha,show Real.sinh (phase i (pt d 0)) =
    f i (pt d 0)/ampN i (pt d 0) from Real.sinh_arsinh _,←sub_div] at he
  have hh := congrArg Real.log he
  rw [Real.log_div (by linarith) ha.ne',Real.log_exp] at hh
  unfold logN
  linarith only [hh]

theorem amp_deriv (ht : t ∈ Icc 0 M) :
    let q := pt d t
    HasDerivAt (fun s => ampN i (pt d s)) (-(b i q*f i q+el i q)*ampN i q) t := by
  intro q
  have ha : 0 < ampN i q := w.amp_pos ht
  have he : en i q = -2*N i q*el i q := en_eq _ (sector d t) (w.radius_pos ht)
  convert! (N_deriv i d t).sqrt (w.N_pos ht).ne' using 1
  change _ = (-2*b i q*f i q*N i q + en i q)/(2*ampN i q)
  rw [he,eq_div_iff (by positivity)]
  linear_combination -2 * (b i q*f i q+el i q) * (amp_sq i (sector d t))

theorem logN_deriv (ht : t ∈ Icc 0 M) :
    let q := pt d t
    HasDerivAt (fun s => logN i (pt d s)) (b i q*f i q + el i q) t := by
  intro q
  have ha := w.amp_pos ht
  convert! ((w.amp_deriv ht).log ha.ne').neg using 1
  unfold q
  field_simp

theorem phase_deriv (ht : t ∈ Icc 0 M) :
    let q := pt d t
    HasDerivAt (fun s => phase i (pt d s)) (b i q*k i q + phaseError i q) t := by
  intro q
  have ha : 0 < ampN i q := w.amp_pos ht
  have hk : 0 < k i q := w.k_pos ht
  have hs : Real.sqrt (1 + (f i q / ampN i q)^2) = k i q/ampN i q := by
    simpa only [phase,Real.cosh_arsinh] using phase_cosh (sector d t) ha
  convert! ((f_deriv i d t).div (w.amp_deriv ht) ha.ne').arsinh using 1
  simp only [Pi.div_apply,smul_eq_mul]
  change _ = (Real.sqrt (1 + (f i q / ampN i q)^2))⁻¹ *
    (((b i q*N i q + ef i q)*ampN i q - f i q*(-(b i q*f i q+el i q)*ampN i q))/(ampN i q)^2)
  rw [hs,phaseError]
  field_simp
  have hh : k i q ^ 2 = f i q ^ 2 + N i q := k_sq i (sector d t)
  linear_combination b i q*hh

theorem clock_deriv (ht : t ∈ Icc 0 M) :
    HasDerivAt (clock d i) (clockError i (pt d 0) (pt d t)) t := by
  convert! ((w.phase_deriv ht).sub
    ((w.logN_deriv ht).const_mul (alpha i*k i (pt d 0)))).sub
      ((hasDerivAt_id' t).const_mul (beta i*k i (pt d 0))) using 1
  unfold clockError
  linear_combination -k i (pt d 0) * (normalization i (sector d t))

end Window
end Bianchi32.Scatter
