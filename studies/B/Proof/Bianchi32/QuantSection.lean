module
public import Bianchi32.CoIdeal
public import Bianchi32.QuantJet

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open Co Transport

theorem seclim_limW_nonneg {a : W} {M : ℝ} (h : limW a M) : 0 ≤ M :=
  le_trans (abs_nonneg _) (h .frame1)

theorem seclim_abs_add_le (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  have hx := abs_le.mp (le_refl |x|)
  have hy := abs_le.mp (le_refl |y|)
  rw [abs_le]
  constructor <;> linarith only [hx.1, hx.2, hy.1, hy.2]

theorem seclim_abs_mul_le {x y B C : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ C) :
    |x * y| ≤ B * C := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg y) (le_trans (abs_nonneg x) hx)

theorem seclim_height_le {a : W} {M : ℝ} (h : limW a M) : |height a| ≤ 2 * M := by
  have hM : 0 ≤ M := seclim_limW_nonneg h
  have hm := abs_le.mp (h .frame1)
  have hu := abs_le.mp (h .frame3)
  have hv := abs_le.mp (h .curvature)
  rw [abs_le]
  unfold height
  simp only [coord] at hm hu hv
  constructor <;> linarith only [hM, hm.1, hm.2, hu.1, hu.2, hv.1, hv.2]

theorem seclim_X_le {a : W} {M : ℝ} (h : limW a M) : |X a| ≤ M := by
  have hm := abs_le.mp (h .frame1)
  have hu := abs_le.mp (h .frame3)
  rw [abs_le]
  unfold X
  simp only [coord] at hm hu
  constructor <;> linarith only [hm.1, hm.2, hu.1, hu.2]

theorem seclim_Z_le {a : W} {M : ℝ} (h : limW a M) : |Z a| ≤ M := by
  have hm := abs_le.mp (h .frame1)
  have hu := abs_le.mp (h .frame3)
  rw [abs_le]
  unfold Z
  simp only [coord] at hm hu
  constructor <;> linarith only [hm.1, hm.2, hu.1, hu.2]

theorem seclim_gram_le {a b : W} {M N : ℝ} (ha : limW a M) (hb : limW b N) :
    |gram a b| ≤ 5 * M * N := by
  have hH : |height a * height b| ≤ 4 * (M * N) := by
    calc
      |height a * height b| ≤ (2 * M) * (2 * N) :=
        seclim_abs_mul_le (seclim_height_le ha) (seclim_height_le hb)
      _ = 4 * (M * N) := by ring
  have hXX : |X a * X b| ≤ M * N := seclim_abs_mul_le (seclim_X_le ha) (seclim_X_le hb)
  have hXZ : |X a * Z b| ≤ M * N := seclim_abs_mul_le (seclim_X_le ha) (seclim_Z_le hb)
  have hZX : |Z a * X b| ≤ M * N := seclim_abs_mul_le (seclim_Z_le ha) (seclim_X_le hb)
  have hZZ : |Z a * Z b| ≤ M * N := seclim_abs_mul_le (seclim_Z_le ha) (seclim_Z_le hb)
  have hH' := abs_le.mp hH
  have hXX' := abs_le.mp hXX
  have hXZ' := abs_le.mp hXZ
  have hZX' := abs_le.mp hZX
  have hZZ' := abs_le.mp hZZ
  have hgram : gram a b = height a * height b -
      (2 * (X a * X b) + X a * Z b + Z a * X b + 2 * (Z a * Z b)) / 6 := by
    unfold gram
    ring
  have h5 : 5 * M * N = 5 * (M * N) := by ring
  rw [hgram, h5, abs_le]
  constructor <;>
    linarith only [hH'.1, hH'.2, hXX'.1, hXX'.2, hXZ'.1, hXZ'.2, hZX'.1, hZX'.2, hZZ'.1, hZZ'.2]

theorem seclim_rot_le {a : W} {M : ℝ} (h : limW a M) : limW (rot a) (3 * M) := by
  have hM : 0 ≤ M := seclim_limW_nonneg h
  have hm := abs_le.mp (h .frame1)
  have hu := abs_le.mp (h .frame3)
  simp only [coord] at hm hu
  intro i
  cases i <;> simp only [coord, rot, abs_le] <;>
    constructor <;> linarith only [hM, hm.1, hm.2, hu.1, hu.2]

theorem seclim_coord_tangent (i : Wall) (Y P : W) (η b θ : ℝ) :
    coord i (tangent Y P η b θ) =
      η * coord i Y + b * coord i (rot P) + θ * coord i P := by
  rcases Y with ⟨Ym, Yu, Yv⟩
  rcases P with ⟨Pm, Pu, Pv⟩
  cases i <;> simp only [coord, tangent, plus, mulW, rot]

theorem section_lim {p : Plan} {e : Jet} {A : ℝ} (hA : 0 < A) (hp : unit e.P)
    (hy : limW e.Y (200*p.T)) (hv : limW e.P 10) (hj : p.T ≤ p.x^7*e.j)
    (ha : |e.a| ≤ A) (hb : e.b ≤ A)
    (hs : height e.U = 0 ∨ ∃ i : Wall, coord i e.U = 0 ∧ 1 ≤ p.x^8 * |coord i e.P|) :
    limW e.U (p.x^30 * p.T * A) := by
  have hj_pos : 0 < e.j := by
    rcases lt_or_ge 0 e.j with h | h
    · exact h
    · have h2 : p.x^7 * e.j ≤ 0 := by
        simpa only [mul_zero] using mul_le_mul_of_nonneg_left h (pow_nonneg p.x0.le 7)
      linarith only [p.T0, hj, h2]
  have hj_ne' : e.j ≠ 0 := ne_of_gt hj_pos
  have hj_ne : J e.Y e.P ≠ 0 := hj_ne'
  let η := eta e.Y e.P e.U
  let tr := transv e.Y e.P e.U
  let θ := height e.U - η * height e.Y
  have hdecomp : e.U = tangent e.Y e.P η tr θ := Co.tangent_decomp e.P e.Y e.U hp hj_ne
  have hTA : 0 ≤ p.T * A := mul_nonneg p.T0.le hA.le
  have h110_x : (110000 : ℝ) ≤ p.x := by linarith only [p.large]
  have hu_le : |η| ≤ A := le_trans (le_max_left |e.u| |e.v|) hb
  have hv_le : |e.v| ≤ A := le_trans (le_max_right |e.u| |e.v|) hb
  have hj_le : |e.j| ≤ 10000 * p.T := by
    calc
      |e.j| = |gram e.Y e.P| := rfl
      _ ≤ 5 * (200 * p.T) * 10 := seclim_gram_le hy hv
      _ = 10000 * p.T := by ring
  have hYY_le : |gram e.Y e.Y| ≤ 200000 * p.T^2 := by
    calc
      |gram e.Y e.Y| ≤ 5 * (200 * p.T) * (200 * p.T) := seclim_gram_le hy hy
      _ = 200000 * p.T^2 := by ring
  have hback_le : |back e.Y e.P| ≤ 100000 * p.x^7 * p.T := by
    have h2j : 0 < 2 * e.j := by linarith only [hj_pos]
    change |gram e.Y e.Y / (2 * e.j)| ≤ 100000 * p.x^7 * p.T
    rw [abs_div, abs_of_pos h2j, div_le_iff₀ h2j]
    have hmul : 200000 * p.T * p.T ≤ 200000 * p.T * (p.x^7 * e.j) :=
      mul_le_mul_of_nonneg_left hj (by linarith only [p.T0])
    calc
      |gram e.Y e.Y| ≤ 200000 * p.T^2 := hYY_le
      _ = 200000 * p.T * p.T := by ring
      _ ≤ 200000 * p.T * (p.x^7 * e.j) := hmul
      _ = 100000 * p.x^7 * p.T * (2 * e.j) := by ring
  have htr_eq : tr = e.v * e.j + back e.Y e.P * e.a := by
    have hv_def : e.v * e.j = tr - back e.Y e.P * e.a := by
      change (tr - back e.Y e.P * e.a) / e.j * e.j = _
      exact div_mul_cancel₀ _ hj_ne'
    linarith only [hv_def]
  have htr_le : |tr| ≤ p.x^8 * p.T * A := by
    have h1 : |e.v * e.j| ≤ A * (10000 * p.T) := seclim_abs_mul_le hv_le hj_le
    have h2 : |back e.Y e.P * e.a| ≤ (100000 * p.x^7 * p.T) * A :=
      seclim_abs_mul_le hback_le ha
    have hx7 : 1 ≤ p.x^7 := by
      simpa only [pow_zero] using Quant.power p.x1 (by decide : 0 ≤ 7)
    have h1' : A * (10000 * p.T) ≤ 10000 * p.x^7 * p.T * A := by
      calc
        A * (10000 * p.T) = 1 * (10000 * (p.T * A)) := by ring
        _ ≤ p.x^7 * (10000 * (p.T * A)) :=
          mul_le_mul_of_nonneg_right hx7 (by linarith only [hTA])
        _ = 10000 * p.x^7 * p.T * A := by ring
    have h110 : 110000 * p.x^7 ≤ p.x^8 :=
      Quant.mul_le p.x1 h110_x (by decide : 7 + 1 ≤ 8)
    calc
      |tr| = |e.v * e.j + back e.Y e.P * e.a| := by rw [htr_eq]
      _ ≤ |e.v * e.j| + |back e.Y e.P * e.a| := seclim_abs_add_le _ _
      _ ≤ 10000 * p.x^7 * p.T * A + (100000 * p.x^7 * p.T) * A :=
        add_le_add (le_trans h1 h1') h2
      _ = (110000 * p.x^7) * (p.T * A) := by ring
      _ ≤ p.x^8 * (p.T * A) := mul_le_mul_of_nonneg_right h110 hTA
      _ = p.x^8 * p.T * A := by ring
  have hrot : limW (rot e.P) (3 * 10) := seclim_rot_le hv
  have hx8 : 1 ≤ p.x^8 := by
    simpa only [pow_zero] using Quant.power p.x1 (by decide : 0 ≤ 8)
  have h230 : 230 * p.x^8 ≤ p.x^9 :=
    Quant.mul_le p.x1 (show (230 : ℝ) ≤ p.x by linarith only [h110_x])
      (by decide : 8 + 1 ≤ 9)
  have hmain : ∀ k : Wall,
      |η * coord k e.Y + tr * coord k (rot e.P)| ≤ p.x^9 * p.T * A := by
    intro k
    have h1 : |η * coord k e.Y| ≤ A * (200 * p.T) := seclim_abs_mul_le hu_le (hy k)
    have h2 : |tr * coord k (rot e.P)| ≤ (p.x^8 * p.T * A) * (3 * 10) :=
      seclim_abs_mul_le htr_le (hrot k)
    have h1' : A * (200 * p.T) ≤ p.x^8 * (200 * (p.T * A)) := by
      calc
        A * (200 * p.T) = 1 * (200 * (p.T * A)) := by ring
        _ ≤ p.x^8 * (200 * (p.T * A)) :=
          mul_le_mul_of_nonneg_right hx8 (by linarith only [hTA])
    calc
      |η * coord k e.Y + tr * coord k (rot e.P)| ≤ |η * coord k e.Y| + |tr * coord k (rot e.P)| :=
        seclim_abs_add_le _ _
      _ ≤ p.x^8 * (200 * (p.T * A)) + (p.x^8 * p.T * A) * (3 * 10) :=
        add_le_add (le_trans h1 h1') h2
      _ = (230 * p.x^8) * (p.T * A) := by ring
      _ ≤ p.x^9 * (p.T * A) := mul_le_mul_of_nonneg_right h230 hTA
      _ = p.x^9 * p.T * A := by ring
  have hθ : |θ| ≤ p.x^17 * p.T * A := by
    rcases hs with hU | ⟨i, hiU, hiP⟩
    · have hθ_eq : θ = -(η * height e.Y) := by
        change height e.U - η * height e.Y = -(η * height e.Y)
        linarith only [hU]
      have hY_h : |height e.Y| ≤ 2 * (200 * p.T) := seclim_height_le hy
      have h400 : (400 : ℝ) ≤ p.x^17 :=
        le_trans (show (400 : ℝ) ≤ p.x by linarith only [h110_x])
          (Quant.single p.x1 (by decide : 1 ≤ 17))
      calc
        |θ| = |-(η * height e.Y)| := by rw [hθ_eq]
        _ = |η * height e.Y| := abs_neg (η * height e.Y)
        _ ≤ A * (2 * (200 * p.T)) := seclim_abs_mul_le hu_le hY_h
        _ = 400 * (p.T * A) := by ring
        _ ≤ p.x^17 * (p.T * A) := mul_le_mul_of_nonneg_right h400 hTA
        _ = p.x^17 * p.T * A := by ring
    · have hci : η * coord i e.Y + tr * coord i (rot e.P) + θ * coord i e.P = 0 := by
        rw [← seclim_coord_tangent i e.Y e.P η tr θ, ← hdecomp]
        exact hiU
      have hθP : θ * coord i e.P = -(η * coord i e.Y + tr * coord i (rot e.P)) := by
        linarith only [hci]
      have hθP_abs : |θ| * |coord i e.P| ≤ p.x^9 * p.T * A := by
        calc
          |θ| * |coord i e.P| = |θ * coord i e.P| := (abs_mul θ (coord i e.P)).symm
          _ = |-(η * coord i e.Y + tr * coord i (rot e.P))| := by rw [hθP]
          _ = |η * coord i e.Y + tr * coord i (rot e.P)| := abs_neg _
          _ ≤ p.x^9 * p.T * A := hmain i
      calc
        |θ| = |θ| * 1 := (mul_one |θ|).symm
        _ ≤ |θ| * (p.x^8 * |coord i e.P|) := mul_le_mul_of_nonneg_left hiP (abs_nonneg θ)
        _ = p.x^8 * (|θ| * |coord i e.P|) := by ring
        _ ≤ p.x^8 * (p.x^9 * p.T * A) :=
          mul_le_mul_of_nonneg_left hθP_abs (pow_nonneg p.x0.le 8)
        _ = (p.x^8 * p.x^9) * (p.T * A) := by ring
        _ ≤ p.x^17 * (p.T * A) :=
          mul_le_mul_of_nonneg_right (Quant.prod p.x1 (by decide : 8 + 9 ≤ 17)) hTA
        _ = p.x^17 * p.T * A := by ring
  intro k
  have hck : coord k e.U =
      (η * coord k e.Y + tr * coord k (rot e.P)) + θ * coord k e.P := by
    rw [hdecomp, seclim_coord_tangent]
  have hθk : |θ * coord k e.P| ≤ (p.x^17 * p.T * A) * 10 :=
    seclim_abs_mul_le hθ (hv k)
  have hx9_17 : p.x^9 ≤ p.x^17 := Quant.power p.x1 (by decide : 9 ≤ 17)
  have hmain' : p.x^9 * p.T * A ≤ p.x^17 * p.T * A := by
    calc
      p.x^9 * p.T * A = p.x^9 * (p.T * A) := by ring
      _ ≤ p.x^17 * (p.T * A) := mul_le_mul_of_nonneg_right hx9_17 hTA
      _ = p.x^17 * p.T * A := by ring
  have h11 : 11 * p.x^17 ≤ p.x^30 :=
    Quant.mul_le p.x1 (show (11 : ℝ) ≤ p.x by linarith only [h110_x])
      (by decide : 17 + 1 ≤ 30)
  calc
    |coord k e.U| = |(η * coord k e.Y + tr * coord k (rot e.P)) + θ * coord k e.P| := by
      rw [hck]
    _ ≤ |η * coord k e.Y + tr * coord k (rot e.P)| + |θ * coord k e.P| :=
      seclim_abs_add_le _ _
    _ ≤ p.x^17 * p.T * A + (p.x^17 * p.T * A) * 10 :=
      add_le_add (le_trans (hmain k) hmain') hθk
    _ = (11 * p.x^17) * (p.T * A) := by ring
    _ ≤ p.x^30 * (p.T * A) := mul_le_mul_of_nonneg_right h11 hTA
    _ = p.x^30 * p.T * A := by ring

end Bianchi32.Quant
