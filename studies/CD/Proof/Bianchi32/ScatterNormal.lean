module
public import Bianchi32.ScatterStability

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! The normal velocity reverses and the tangent is preserved up to
Lipschitz errors proportional to the cut potential. The value and
Lipschitz bounds are simultaneous, including for different sign sheets. -/

variable {i : Wall} {d e : Data} {L H M B D V t : ℝ}

def poly (M B : ℝ) := B^3 * (1+M)
def tailFactor (L M B : ℝ) := poly M B * tiny L

namespace Scale
variable (s : Scale L H M B)
include s

theorem poly_lower : B^3 ≤ poly M B :=
  le_mul_of_one_le_right (pow_nonneg s.pos.le _) (by linarith only [s.horizon])

theorem poly_inv : B ≤ poly M B :=
  (show B ≤ B^3 by linarith only [pow_le_pow_right₀ s.inverse (show 1 ≤ 3 by decide)]).trans s.poly_lower

theorem poly_one : 1 ≤ poly M B := s.inverse.trans s.poly_inv

theorem phase_poly : phaseLip M B ≤ 10^7*poly M B := by
  unfold phaseLip poly
  linarith only [mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ s.inverse (show 2 ≤ 3 by decide)) (by linarith [s.horizon] : 0 ≤ 1+M)]

theorem small_pos : 0 < tailFactor L M B := mul_pos (zero_lt_one.trans_le s.poly_one) (tiny_pos _)

theorem small_upper : tailFactor L M B ≤ poly M B :=
  mul_le_of_le_one_right (zero_le_one.trans s.poly_one) (tiny_le_one s.level)

theorem tiny_small : tiny L ≤ tailFactor L M B :=
  le_mul_of_one_le_left (tiny_pos _).le s.poly_one

end Scale

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem saturated :
    Est D (1000000000*tailFactor L M B)
      (f i (pt d M)-k i (pt d M)) (f i (pt e M)-k i (pt e M)) := by
  have he {d : Data} (u : Window d i L H M B) :
      f i (pt d M)-k i (pt d M) =
        k i (pt d M)*(Real.tanh (phase i (pt d M))-1) := by
    conv_lhs => lhs; rw [phase_velocity (sector d M) (u.amp_pos u.stop) (u.k_pos u.stop)]
    ring
  have ht {d : Data} (u : Window d i L H M B) :
      |k i (pt d M)*(Real.tanh (phase i (pt d M))-1)| ≤ 1000000000*tailFactor L M B := by
    rw [abs_mul,abs_of_pos (u.k_pos u.stop)]
    have hh := mul_le_mul (k_bounds i (sector d M)).2 (tanh_tail u.phase_clear)
      (abs_nonneg _) (by norm_num)
    linarith only [hh,u.toScale.tiny_small,tiny_pos L]
  rw [he w,he v]
  refine ⟨ht w,ht v,?_⟩
  have hh := tanh_tail_lip w.phase_clear v.phase_clear
  have hk := w.k_lip v h w.stop
  have hg := w.phase_lip v h w.stop
  have ha := w.toScale
  have ht := tiny_pos L
  have hp := zero_lt_one.trans_le ha.poly_one
  have hd := h.D0
  have hc := (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 4*tiny L))
  have hs := hh.trans hc
  have hs' : |(Real.tanh (phase i (pt d M))-1)-(Real.tanh (phase i (pt e M))-1)| ≤
      4*tiny L*(phaseLip M B*budget L D V) := by rwa [sub_sub_sub_cancel_right]
  have hq := product_error hk hs'
    ((abs_of_pos (w.k_pos w.stop)).trans_le (k_bounds i (sector d M)).2)
    (tanh_tail v.phase_clear)
  have h1 := mul_le_mul ha.phase_poly (h.upper w.level) (h.pos L) (by positivity)
  have h2 := mul_le_mul ha.poly_inv (h.upper w.level) (h.pos L) hp.le
  unfold tailFactor
  linarith only [hq,mul_le_mul_of_nonneg_left h1 ht.le,mul_le_mul_of_nonneg_left h2 ht.le,
    mul_nonneg ht.le (mul_nonneg hp.le hd)]

theorem normal_error :
    Est D (10^11*tailFactor L M B)
      (f i (pt d M)+f i (pt d 0)) (f i (pt e M)+f i (pt e 0)) := by
  have hh := ((w.saturated v h).add (w.k_change v h.close w.stop)).add (w.incident_error v h)
  have hx {a b c d : ℝ} : a-b+(b-c)+(c+d) = a+d := by ring
  rw [hx,hx] at hh
  exact hh.mono h.D0 (by
    have hu := mul_le_mul_of_nonneg_right w.toScale.poly_lower (tiny_pos L).le
    rw [←tailFactor] at hu
    linarith only [hu,w.toScale.tiny_small,w.toScale.small_pos])

theorem normal_est :
    Est D (2*10^11*poly M B) (f i (pt d M)) (f i (pt e M)) := by
  have hf := (scalar_est i h.D0 (sector d 0) (sector e 0) h.close.dir).2.1
  have hh := (w.normal_error v h).sub hf
  rw [add_sub_cancel_right,add_sub_cancel_right] at hh
  exact hh.mono h.D0 (by linarith only [w.toScale.small_upper,w.toScale.poly_one])

end Window
end Bianchi32.Scatter
