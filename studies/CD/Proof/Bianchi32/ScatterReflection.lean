module
public import Bianchi32.ScatterNormal

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Chamber
open BianchiPast (Sector)
open scoped Topology

/-! Convert reversal in the active coordinate back to normalized
physical velocities. The ideal comparison acts on the actual incident
velocity, including the radial deficit at the finite cut. -/

variable {q p : State} {i : Wall} {d e : Data} {L H M B D V : ℝ}

def ideal (i : Wall) (q : State) := unitDir (reflect i (vel q))
def dx (i : Wall) (q p : State) := p 0 - X (ideal i q)
def dz (i : Wall) (q p : State) := p 1 - Z (ideal i q)
def dirError (i : Wall) (d : Data) (M : ℝ) (j : Wall) :=
  coord j (vel (pt d M)) - coord j (ideal i (pt d 0))

def rapid (L M B : ℝ) : ℝ := 10^31 * poly M B * tailFactor L M B

theorem frame_ideal (hi : i ≠ .curvature) (q : State) :
    ideal i q = reflect i (vel q) := by
  have hh : height (reflect i (vel q)) = 1 := by
    cases i with
    | curvature => exact (hi rfl).elim
    | frame1 | frame3 => simp only [height,reflect,vel,ray]; ring
  simp [ideal,unitDir,hh,Transport.mulW]

theorem ideal_ray (i : Wall) (h : Sector q) :
    ideal i q = ray (X (ideal i q)) (Z (ideal i q)) := by
  have hh : height (reflect i (vel q)) ≠ 0 := by
    have := (widths h).1
    unfold width at this
    cases i <;> simp only [height,reflect,vel,ray] <;> linarith
  have hs : height (ideal i q) = 1 := by
    have he (P : W) : height (unitDir P) = (height P)⁻¹ * height P := by
      simp only [height,unitDir,Transport.mulW]; ring
    rw [ideal,he,inv_mul_cancel₀ hh]
  simp only [height] at hs
  generalize ideal i q = P at *
  cases P
  simp only [ray,X,Z,W.mk.injEq]
  exact ⟨by ring,by ring,by linarith⟩

theorem curve_denom (h : Sector q) :
    1 ≤ 2+f .curvature q ∧ 1 ≤ 2-f .curvature q := by
  have hh := (amplitude .curvature h).2.2.1
  rw [alpha] at hh
  have hf := abs_le.mp (k_bounds .curvature h).1
  constructor <;> linarith

theorem width_eq (h : Sector q) :
    width q = 6*(2-f .curvature q)⁻¹ := by
  have hp := width_pos h
  rw [←div_eq_mul_inv,eq_div_iff (zero_lt_one.trans_le (curve_denom h).2).ne',f]
  field_simp
  ring

theorem curve_ideal (h : Sector q) :
    X (ideal .curvature q) = -4 + 6*(2+f .curvature q)⁻¹ ∧
    Z (ideal .curvature q) = 2 + z .curvature q*(X (ideal .curvature q)+4) := by
  have hs := (abs_le.mp (BianchiPast.coord _ h.1 0)).1
  have hp := width_pos h
  have hd : 0 < 1+2*(1+q 0)/3 := by linarith
  have he := zero_lt_one.trans_le (curve_denom h).1
  have hx (a : W) : X (unitDir a) = X a / height a := by
    unfold X unitDir Transport.mulW
    ring
  have hz (a : W) : Z (unitDir a) = Z a / height a := by
    unfold Z unitDir Transport.mulW
    ring
  obtain ⟨ha,hx',hz'⟩ := chord_exit _ (q 1) hs
  rw [ideal,vel,hx,hz,ha,hx',hz']
  constructor
  · congr 1
    rw [←div_eq_mul_inv,div_eq_div_iff hd.ne' he.ne',f]
    field_simp
    unfold width
    ring
  · rw [z]
    change 2+(q 1-2)/(1+2*(1+q 0)/3) =
      2+(q 1-2)*(width q)⁻¹*(-4+width q/(1+2*(1+q 0)/3)+4)
    field_simp
    ring

theorem curve_errors (hq : Sector q) (hp : Sector p) :
    dx .curvature q p = width p * (f .curvature p + f .curvature q) * (2+f .curvature q)⁻¹ ∧
    dz .curvature q p = width p * (z .curvature p - z .curvature q) +
      z .curvature q * dx .curvature q p := by
  have hw := width_pos hp
  have he := zero_lt_one.trans_le (curve_denom hq).1
  constructor
  · rw [dx,(curve_ideal hq).1,←div_eq_mul_inv,←div_eq_mul_inv,eq_div_iff he.ne']
    rw [sub_mul,add_mul,div_mul_cancel₀ _ he.ne']
    rw [show f .curvature p = 2-6*(width p)⁻¹ from rfl]
    field_simp
    unfold width
    ring
  · rw [dz,dx,(curve_ideal hq).2,show z .curvature p = (p 1-2)*(width p)⁻¹ from rfl]
    field_simp
    unfold width
    ring

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem curve_reflection (hi : i = .curvature) :
    Est D (10^29*poly M B*tailFactor L M B)
      (dx i (pt d 0) (pt d M)) (dx i (pt e 0) (pt e M)) ∧
    Est D (10^29*poly M B*tailFactor L M B)
      (dz i (pt d 0) (pt d M)) (dz i (pt e 0) (pt e M)) := by
  subst i
  have hd := h.D0
  have hm := w.toScale.poly_one
  have ht := w.toScale.small_pos
  have hp := mul_le_mul_of_nonneg_right hm ht.le
  obtain ⟨_,hf,hz⟩ := scalar_est .curvature hd (sector d 0) (sector e 0) h.close.dir
  have hinv := ((Est.const hd 2).add hf).inv_unit hd
    (curve_denom (sector d 0)).1 (curve_denom (sector e 0)).1 (by norm_num)
  have he := ((Est.const hd 2).sub (w.normal_est v h)).mono hd
    (B := 3*10^11*poly M B) (by norm_num; linarith only [hm])
  have hw : Est D (2*10^12*poly M B) (width (pt d M)) (width (pt e M)) := by
    rw [width_eq (sector d M),width_eq (sector e M)]
    exact ((he.inv_unit hd (curve_denom (sector d M)).2 (curve_denom (sector e M)).2
      (by linarith only [hm])).scale 6).mono hd (by norm_num; linarith only [hm])
  have hx : Est D (10^26*poly M B*tailFactor L M B)
      (dx .curvature (pt d 0) (pt d M)) (dx .curvature (pt e 0) (pt e M)) := by
    rw [(curve_errors (sector d 0) (sector d M)).1,(curve_errors (sector e 0) (sector e M)).1]
    exact ((hw.mul (w.normal_error v h)).mul hinv).mono hd
      (by norm_num; linarith only [ht,hp])
  have hz' := (w.z_change v h.close w.stop).mono hd w.toScale.tiny_small
  refine ⟨hx.mono hd (by linarith only [hp,ht]),?_⟩
  rw [(curve_errors (sector d 0) (sector d M)).2,(curve_errors (sector e 0) (sector e M)).2]
  exact ((hw.mul hz').add (hz.mul hx)).mono hd (by linarith only [hp,ht])

theorem reflected :
    Est D (10^29*poly M B*tailFactor L M B)
      (dx i (pt d 0) (pt d M)) (dx i (pt e 0) (pt e M)) ∧
    Est D (10^29*poly M B*tailFactor L M B)
      (dz i (pt d 0) (pt d M)) (dz i (pt e 0) (pt e M)) := by
  by_cases hi : i = .curvature
  · exact w.curve_reflection v h hi
  have hd := h.D0
  have ht := w.toScale.small_pos
  have hp := mul_le_mul_of_nonneg_right w.toScale.poly_one ht.le
  have hf := w.normal_error v h
  have hz := (w.z_change v h.close w.stop).mono hd w.toScale.tiny_small
  cases i with
  | curvature => exact (hi rfl).elim
  | frame1 =>
    have ex (p q : State) : dx .frame1 q p = z .frame1 p - z .frame1 q := by
      rw [dx,frame_ideal hi]
      simp only [X,reflect,vel,ray,z]
      ring
    have ez (p q : State) : dz .frame1 q p =
        (1/2)*((f .frame1 p+f .frame1 q) - (z .frame1 p-z .frame1 q)) := by
      rw [dz,frame_ideal hi]
      simp only [Z,reflect,vel,ray,z,f,coord]
      ring
    rw [ex,ex,ez,ez]
    exact ⟨hz.mono hd (by linarith only [ht,hp]),((hf.sub hz).scale (1/2)).mono hd
      (by norm_num; linarith only [ht,hp])⟩
  | frame3 =>
    have ex (p q : State) : dx .frame3 q p =
        (-1/2)*((f .frame3 p+f .frame3 q) + (z .frame3 p-z .frame3 q)) := by
      rw [dx,frame_ideal hi]
      simp only [X,reflect,vel,ray,z,f,coord]
      ring
    have ez (p q : State) : dz .frame3 q p = z .frame3 p - z .frame3 q := by
      rw [dz,frame_ideal hi]
      simp only [Z,reflect,vel,ray,z]
      ring
    rw [ex,ex,ez,ez]
    exact ⟨((hf.add hz).scale (-1/2)).mono hd (by norm_num; linarith only [ht,hp]),
      hz.mono hd (by linarith only [ht,hp])⟩

/-- Pairwise estimate in all three physical velocity components. -/
theorem directional (j : Wall) :
    Est D (Scatter.rapid L M B) (dirError i d M j) (dirError i e M j) := by
  obtain ⟨hx,hz⟩ := w.reflected v h
  have ht := w.toScale.small_pos
  have hp := mul_le_mul_of_nonneg_right w.toScale.poly_one ht.le
  have hh {d : Data} : dirError i d M j =
      coord j (ray (dx i (pt d 0) (pt d M)) (dz i (pt d 0) (pt d M))) -
      coord j (ray 0 0) := by
    rw [dirError,ideal_ray i (sector d 0)]
    cases j <;> simp only [coord,ray,vel,dx,dz] <;> ring
  rw [hh,hh]
  cases j with
  | frame1 =>
    simp only [coord,ray,mul_zero,add_zero,sub_zero]
    exact (hx.add (hz.scale 2)).mono h.D0 (by unfold Scatter.rapid; norm_num; linarith only [ht,hp])
  | frame3 =>
    simp only [coord,ray,mul_zero,sub_zero]
    exact ((hx.scale (-2)).sub hz).mono h.D0 (by unfold Scatter.rapid; norm_num; linarith only [ht,hp])
  | curvature =>
    simp only [coord,ray,mul_zero,add_zero,add_sub_cancel_left]
    exact (hx.scale 2).mono h.D0 (by unfold Scatter.rapid; norm_num; linarith only [ht,hp])

end Window
end Bianchi32.Scatter
