module
public import Bianchi32.GrowthCorrection
public import Bianchi32.JacBase
public import Bianchi32.FlightBounds

@[expose] public section
noncomputable section
namespace Bianchi32.Growth
open BianchiZero BianchiPast BianchiAttractor Set Filter

variable {q : State} {f : ℝ → State} {t : ℝ}

lemma ll_nonneg (hs : q ∈ space) (hr : 0 < q 2) (ha : 0 < q 5) : 0 ≤ ll q := by
  obtain ⟨_, hu, hv⟩ := walls_nonneg hs hr ha
  unfold vv at hv
  linarith

lemma I_nonneg (hs : q ∈ space) (hr : 0 < q 2) (ha : 0 < q 5) : 0 ≤ I q := by
  have hm := (walls_nonneg hs hr ha).1
  have hl := ll_nonneg hs hr ha
  have hz := (abs_le.mp (BianchiPast.coord q hs 1)).2
  have h1 : 0 ≤ (2 - q 1) * mm q := mul_nonneg (by linarith) hm
  linarith only [support_lower hs hr ha, hl, h1]

lemma e_le_four_sub (hs : q ∈ space) (ha : 0 < q 5) : ee q ≤ 4 * (2 - q 1) := by
  by_cases hu : 1 / 4 ≤ 2 - q 1
  · linarith only [e_le ha, hu]
  · push Not at hu
    set u := 2 - q 1
    set w := q 0 / 2 + 1
    have hsp := sphere hs ha
    have hmx := mixed hs ha
    have hhs := hsq ha
    have hB : 0 ≤ Bsq q := (Bsq_pos ha).le
    have hss_pos : 0 < ss q ^ 2 := by
      refine (sq_nonneg (ss q)).lt_of_ne' ?_
      intro h0
      have hs0 : ss q = 0 := sq_eq_zero_iff.mp h0
      have hq0 : q 0 = 0 := by
        rw [hs0, mul_zero, zero_mul] at hmx
        linarith
      have hzz : zz q = q 1 := by simp [zz, hq0]
      have hq1 : 7 / 4 < q 1 := by
        dsimp only [u] at hu
        linarith
      have hq1_sq : (49 : ℝ) / 16 < q 1 ^ 2 := by
        have hsq' : 0 ≤ (q 1 - 7 / 4) ^ 2 := sq_nonneg _
        have hid' : q 1 ^ 2 - 49 / 16 = (q 1 - 7 / 4) ^ 2 + 7 / 2 * (q 1 - 7 / 4) := by ring
        linarith only [hq1, hsq', hid']
      rw [hzz, h0] at hsp
      linarith only [hsp, hB, sq_nonneg (q 2), hq1_sq]
    have hid : (1 - u) * (3 * q 0 ^ 2 - 4 * (1 - 4 * u) * (3 - zz q ^ 2)) =
        (4 * (1 - u) * w - (2 + 5 * u - 4 * u ^ 2)) ^ 2 + 3 * u ^ 2 * (1 - 4 * u) := by
      dsimp only [u, w]
      unfold zz
      ring
    have h1u : 0 < 1 - u := by linarith
    have h4u : 0 ≤ 1 - 4 * u := by linarith
    have hrhs : 0 ≤ (4 * (1 - u) * w - (2 + 5 * u - 4 * u ^ 2)) ^ 2 +
        3 * u ^ 2 * (1 - 4 * u) := by positivity
    have hpoly : 4 * (1 - 4 * u) * (3 - zz q ^ 2) ≤ 3 * q 0 ^ 2 := by
      rw [mul_sub] at hid
      have hprod : (1 - u) * (4 * (1 - 4 * u) * (3 - zz q ^ 2)) ≤ (1 - u) * (3 * q 0 ^ 2) := by
        linarith only [hid, hrhs]
      exact le_of_mul_le_mul_left hprod h1u
    have hss_le : ss q ^ 2 ≤ 1 - zz q ^ 2 / 3 := by
      linarith only [hsp, hB, sq_nonneg (q 2)]
    have hq0_sq : q 0 ^ 2 = 4 * (ss q ^ 2 * hh q ^ 2) := by
      have hmx2 : (-q 0) ^ 2 = (2 * ss q * hh q) ^ 2 := by rw [hmx]
      linarith only [hmx2, show (-q 0) ^ 2 = q 0 ^ 2 by ring,
        show (2 * ss q * hh q) ^ 2 = 4 * (ss q ^ 2 * hh q ^ 2) by ring]
    have h1 : (1 - 4 * u) * ss q ^ 2 ≤ (1 - 4 * u) * (1 - zz q ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left hss_le h4u
    have h2 : (1 - 4 * u) * (1 - zz q ^ 2 / 3) ≤ ss q ^ 2 * hh q ^ 2 := by
      have hmul12 : 12 * ((1 - 4 * u) * (1 - zz q ^ 2 / 3)) =
          4 * (1 - 4 * u) * (3 - zz q ^ 2) := by ring
      linarith only [hpoly, hq0_sq, hmul12]
    have h3 : ss q ^ 2 * hh q ^ 2 + ss q ^ 2 * ee q = ss q ^ 2 := by
      rw [← mul_add, hhs, mul_one]
    have h4 : (1 - 4 * u) * ss q ^ 2 = ss q ^ 2 - ss q ^ 2 * (4 * u) := by ring
    have hmul' : ss q ^ 2 * ee q ≤ ss q ^ 2 * (4 * u) := by
      linarith only [h1, h2, h3, h4]
    exact le_of_mul_le_mul_left hmul' hss_pos

lemma S_nonneg {S : ℝ → ℝ} (hS0 : S 0 = 0)
    (hS : ∀ s, HasDerivAt S (2 * radial (f s)) s) (ht : 0 ≤ t) : 0 ≤ S t := by
  have hm := mono_of_rate (g := S) ht fun u _ =>
    ⟨2 * radial (f u), hS u, by unfold radial; positivity⟩
  linarith only [hS0, hm]

lemma tE_le {S : ℝ → ℝ} (h : Path f) (hr : ∀ s, 0 < f s 2) (ha : ∀ s, 0 < f s 5)
    (hS0 : S 0 = 0) (hS : ∀ s, HasDerivAt S (2 * radial (f s)) s) (ht : 0 ≤ t) :
    t * ee (f t) ≤ 12 * (I (f t) + S t) := by
  have hclock : mm (f 0) + 2 * ll (f 0) + 3 * S 0 - 2 * 0 ≤
      mm (f t) + 2 * ll (f t) + 3 * S t - 2 * t := by
    refine mono_of_rate (g := fun s => mm (f s) + 2 * ll (f s) + 3 * S s - 2 * s) ht ?_
    intro u _
    obtain ⟨hd, hge, _⟩ := clock h (hr u) (ha u) (hS u)
    refine ⟨4 + f u 0 - 2, ?_, by linarith⟩
    convert! hd.sub ((hasDerivAt_id' u).const_mul 2) using 1
    ring
  have hm0 := (walls_nonneg (h.stays 0) (hr 0) (ha 0)).1
  have hl0 := ll_nonneg (h.stays 0) (hr 0) (ha 0)
  have ht2 : 2 * t ≤ mm (f t) + 2 * ll (f t) + 3 * S t := by
    linarith only [hclock, hm0, hl0, hS0]
  have he0 := e_nonneg (ha t)
  have he1 := e_le (ha t)
  have hmul := mul_le_mul_of_nonneg_right ht2 he0
  have hmt := (walls_nonneg (h.stays t) (hr t) (ha t)).1
  have hlt := ll_nonneg (h.stays t) (hr t) (ha t)
  have hSt := S_nonneg hS0 hS ht
  have hez := mul_le_mul_of_nonneg_left (e_le_four_sub (h.stays t) (ha t)) hmt
  have hle := mul_le_mul_of_nonneg_left he1 hlt
  have hSe := mul_le_mul_of_nonneg_left he1 hSt
  rw [mul_one] at hle hSe
  have hsup := support_lower (h.stays t) (hr t) (ha t)
  have hmul_exp : (mm (f t) + 2 * ll (f t) + 3 * S t) * ee (f t) =
      mm (f t) * ee (f t) + 2 * (ll (f t) * ee (f t)) + 3 * (S t * ee (f t)) := by ring
  have ht2_exp : 2 * t * ee (f t) = 2 * (t * ee (f t)) := by ring
  have hez_exp : mm (f t) * (4 * (2 - f t 1)) = 4 * ((2 - f t 1) * mm (f t)) := by ring
  linarith only [hmul, hmul_exp, ht2_exp, hez, hez_exp, hle, hSe, hsup, hlt, hSt]

lemma P_nonneg (ha : 0 < q 5) : 0 ≤ P q :=
  (c_nonneg q).trans (c_le_P ha)

lemma dF_ge {K : ℝ} (hs : q ∈ space) (ha : 0 < q 5) (hb : 0 < B q)
    (ht : 0 ≤ t) (hK : 1 ≤ K) (hw : 1 ≤ Real.log (B q) + M K t q) :
    ee q - 600 * M K t q * P q ≤ dF K t q := by
  set m := M K t q
  set W := Real.log (B q) + m
  set V := U q * W - m - 4
  have he0 := e_nonneg ha
  have he1 := e_le ha
  have hc0 := c_nonneg q
  have hP0 := P_nonneg ha
  have hm1 : 1 ≤ m := hK.trans (M_ge ha ht)
  have hm0 : 0 ≤ m := by linarith
  have hW0 : 0 ≤ W := by linarith
  have hW5 : W ≤ 5 * m := by
    dsimp only [W]
    linarith only [W_le hs ha hb, hm1]
  have hU := abs_le.mp (U_abs hb)
  have hP_m : P q ≤ m * P q := le_mul_of_one_le_left hP0 hm1
  have hc_mP : cost q ≤ m * P q := (c_le_P ha).trans hP_m
  have hec : ee q * cost q ≤ m * P q := by
    have h1 := mul_le_mul_of_nonneg_right he1 hc0
    rw [one_mul] at h1
    exact h1.trans hc_mP
  have hT1 : -(120 * (m * P q)) ≤ -4 * ee q * A q * V := by
    have hUW_le : U q * W ≤ W := by
      have := mul_le_mul_of_nonneg_right hU.2 hW0
      rwa [one_mul] at this
    have hUW_ge : -W ≤ U q * W := by
      have := mul_le_mul_of_nonneg_right hU.1 hW0
      linarith only [this, show (-1 : ℝ) * W = -W by ring]
    have hV_le : V ≤ 0 := by
      dsimp only [V, W] at hUW_le ⊢
      linarith only [hUW_le, W_le hs ha hb]
    have hV_ge : -(10 * m) ≤ V := by
      dsimp only [V]
      linarith only [hUW_ge, hW5, hm1]
    have hAV1 : (-B q) * (-V) ≤ A q * (-V) :=
      mul_le_mul_of_nonneg_right (abs_le.mp (A_le q)).1 (by linarith)
    have hAV2 : B q * (-V) ≤ B q * (10 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (B_nonneg q)
    have hAV : -(B q * (10 * m)) ≤ A q * (-V) := by
      have hneg : (-B q) * (-V) = -(B q * (-V)) := by ring
      linarith only [hAV1, hAV2, hneg]
    have hmul := mul_le_mul_of_nonneg_left hAV (show 0 ≤ 4 * ee q by linarith)
    have heB : 40 * m * (ee q * B q) ≤ 40 * m * (3 * P q) :=
      mul_le_mul_of_nonneg_left (eB_le ha) (by linarith)
    have hlhs : 4 * ee q * (-(B q * (10 * m))) = -(40 * m * (ee q * B q)) := by ring
    have hrhs : 4 * ee q * (A q * (-V)) = -4 * ee q * A q * V := by ring
    have h120 : 40 * m * (3 * P q) = 120 * (m * P q) := by ring
    linarith only [hmul, heB, hlhs, hrhs, h120]
  have hT2 : 4 * ee q ^ 2 * (1 - U q ^ 2) - 200 * (m * P q) ≤ ee q * (dU q * W) := by
    have hdU := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (dU_ge hb) hW0) he0
    have hU2 : 0 ≤ 1 - U q ^ 2 := by nlinarith only [hU.1, hU.2]
    have h2a : 4 * ee q ^ 2 * (1 - U q ^ 2) ≤ 4 * ee q ^ 2 * (1 - U q ^ 2) * W :=
      le_mul_of_one_le_right (by positivity) hw
    have h2b1 : ee q * cost q * W ≤ cost q * W := by
      have h1 := mul_le_mul_of_nonneg_right he1 hc0
      rw [one_mul] at h1
      exact mul_le_mul_of_nonneg_right h1 hW0
    have h2b2 : cost q * W ≤ cost q * (5 * m) := mul_le_mul_of_nonneg_left hW5 hc0
    have h2b3 : cost q * (5 * m) ≤ P q * (5 * m) :=
      mul_le_mul_of_nonneg_right (c_le_P ha) (by linarith)
    have hexp : ee q * ((4 * ee q * (1 - U q ^ 2) - 40 * cost q) * W) =
        4 * ee q ^ 2 * (1 - U q ^ 2) * W - 40 * (ee q * cost q * W) := by ring
    have h200 : 40 * (P q * (5 * m)) = 200 * (m * P q) := by ring
    linarith only [hdU, hexp, h2a, h2b1, h2b2, h2b3, h200]
  have hT3 : 4 * ee q ^ 2 * U q ^ 2 - 20 * (m * P q) ≤ ee q * (U q * (dB q / B q)) := by
    have h3err : |U q * (dB q / B q - 4 * ee q * U q)| ≤ 20 * cost q := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (U_abs hb)).trans (dlogB_err hb)
    have h3a : 4 * ee q * U q ^ 2 - 20 * cost q ≤ U q * (dB q / B q) := by
      have h1 := (abs_le.mp h3err).1
      have h2 : U q * (dB q / B q - 4 * ee q * U q) =
          U q * (dB q / B q) - 4 * ee q * U q ^ 2 := by ring
      linarith only [h1, h2]
    have h3b := mul_le_mul_of_nonneg_left h3a he0
    have hexp : ee q * (4 * ee q * U q ^ 2 - 20 * cost q) =
        4 * ee q ^ 2 * U q ^ 2 - 20 * (ee q * cost q) := by ring
    linarith only [h3b, hexp, hec]
  have hT4 : -(1 / 5) * ee q - 240 * (m * P q) ≤ ee q * ((U q - 1) * dM t q) := by
    have h1U0 : 0 ≤ 1 - U q := by linarith only [hU.2]
    have h1U2 : 1 - U q ≤ 2 := by linarith only [hU.1]
    have h4a : (1 - U q) * dM t q ≤ (1 - U q) * (1 / 10 + 40 * B q) :=
      mul_le_mul_of_nonneg_left (dM_le ha ht) h1U0
    have h4b : (1 - U q) * (1 / 10 + 40 * B q) ≤ 2 * (1 / 10 + 40 * B q) :=
      mul_le_mul_of_nonneg_right h1U2 (by linarith [B_nonneg q])
    have h4c : -(1 / 5 + 80 * B q) ≤ (U q - 1) * dM t q := by
      have hneg : (U q - 1) * dM t q = -((1 - U q) * dM t q) := by ring
      linarith only [h4a, h4b, hneg]
    have h4d := mul_le_mul_of_nonneg_left h4c he0
    have hexp : ee q * (-(1 / 5 + 80 * B q)) = -(1 / 5) * ee q - 80 * (ee q * B q) := by ring
    linarith only [h4d, hexp, eB_le ha, hP_m]
  have he2 : ee q ^ 2 = ee q - ee q * hh q ^ 2 := by
    have h1 : ee q * (hh q ^ 2 + ee q) = ee q := by rw [hsq ha, mul_one]
    have h2 : ee q * (hh q ^ 2 + ee q) = ee q * hh q ^ 2 + ee q ^ 2 := by ring
    linarith only [h1, h2]
  have heh : ee q * hh q ^ 2 ≤ m * P q := by
    have h1 : ee q * hh q ^ 2 ≤ P q := by unfold P; linarith only [hc0]
    exact h1.trans hP_m
  have hdF_exp : dF K t q = -4 * ee q * A q * V + ee q * (dU q * W) +
      ee q * (U q * (dB q / B q)) + ee q * ((U q - 1) * dM t q) := by
    dsimp only [V, W, m]
    unfold dF
    ring
  have hsum : 4 * ee q ^ 2 * (1 - U q ^ 2) + 4 * ee q ^ 2 * U q ^ 2 = 4 * ee q ^ 2 := by ring
  have h600 : 600 * m * P q = 600 * (m * P q) := by ring
  have hmP0 : 0 ≤ m * P q := mul_nonneg hm0 hP0
  linarith only [hT1, hT2, hT3, hT4, he2, heh, hdF_exp, hsum, h600, he0, hmP0]

lemma M_le_half_exp {K g : ℝ} (ha : 0 < q 5) (ht : 0 ≤ t) (hK : 1 ≤ K)
    (hg : 1 ≤ g) (hte : t * ee q ≤ 12 * g) :
    M K t q ≤ (K + 1130) * Real.exp (Real.log g / 2) := by
  set r := Real.exp (Real.log g / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hg_pos : 0 < g := by linarith
  have hr_sq : r ^ 2 = g := by
    dsimp only [r]
    rw [sq, ← Real.exp_add, show Real.log g / 2 + Real.log g / 2 = Real.log g by ring,
      Real.exp_log hg_pos]
  have hr1 : 1 ≤ r := by nlinarith only [hr_pos, hr_sq, hg]
  have hlog_r : Real.log g / 2 ≤ r - 1 := by
    have h1 := Real.log_le_sub_one_of_pos hr_pos
    dsimp only [r] at h1
    rwa [Real.log_exp] at h1
  have hpos : 0 < 100 + t * ee q := by linarith [mul_nonneg ht (e_nonneg ha)]
  have hle : 100 + t * ee q ≤ 112 * g := by linarith
  have hlog1 : Real.log (100 + t * ee q) ≤ Real.log (112 * g) :=
    Real.log_le_log hpos hle
  rw [Real.log_mul (by norm_num) hg_pos.ne'] at hlog1
  have hlog112 : Real.log 112 ≤ 111 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 112)]
  have hKr : K ≤ K * r := le_mul_of_one_le_right (by linarith) hr1
  unfold M
  rw [add_mul]
  linarith only [hlog1, hlog112, hlog_r, hr1, hKr]

theorem support_growth_path {S : ℝ → ℝ}
    (h : Path f) (hr : ∀ s, 0 < f s 2) (ha : ∀ s, 0 < f s 5)
    (hS0 : S 0 = 0) (hS : ∀ s, HasDerivAt S (2 * radial (f s)) s)
    (htiny : ∀ᶠ j : ℕ in atTop, ((2 + (j : ℝ)) ^ 5)⁻¹ ≤ |yy (f j)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → 1 + I (f t) ≤ C * Real.exp (S t) := by
  obtain ⟨K, hK, hB⟩ := B_floor h ha htiny
  let G : ℝ → ℝ := fun s => 1 + I (f s) + S s - F K s (f s)
  let C₁ : ℝ := 601 * (K + 1130)
  let Q : ℝ → ℝ := fun s => Real.exp ((Real.log (G s) - S s) / 2)
  let H : ℝ → ℝ := fun s => (C₁ / 2) * (Real.exp (-S s / 2) * L (f s)) - Q s
  have hC1 : 0 < C₁ := by dsimp only [C₁]; linarith
  have hG_lb : ∀ s, 0 ≤ s → 1 + I (f s) + S s ≤ G s ∧ 1 ≤ G s := by
    intro s hs
    have hF := F_nonpos (h.stays s) (ha s) (hB s hs).1 (hB s hs).2
    have hI := I_nonneg (h.stays s) (hr s) (ha s)
    have hSs := S_nonneg hS0 hS hs
    dsimp only [G]
    exact ⟨by linarith, by linarith⟩
  have hH_deriv : ∀ s, 0 ≤ s → ∃ d : ℝ, HasDerivAt H d s ∧ 0 ≤ d := by
    intro s hs
    have hG1 : 1 ≤ G s := (hG_lb s hs).2
    have hGpos : 0 < G s := by linarith
    have hG_IS : I (f s) + S s ≤ G s := by linarith [(hG_lb s hs).1]
    let dG := 2 * radial (f s) * I (f s) + defectRate (f s) + 2 * radial (f s) - dF K s (f s)
    have hdG : HasDerivAt G dG s := by
      dsimp only [G, dG]
      exact (((derivI h (hr s) (ha s)).const_add 1).add (hS s)).sub
        (derivF K h ha hs (hB s hs).1)
    have hrate := rate_upper (h.stays s) (hr s) (ha s)
    have hdF := dF_ge (h.stays s) (ha s) (hB s hs).1 hs hK (hB s hs).2
    have hF := F_nonpos (h.stays s) (ha s) (hB s hs).1 (hB s hs).2
    have hSs := S_nonneg hS0 hS hs
    have hrad : 0 ≤ radial (f s) := by unfold radial; positivity
    have hrad_G : 2 * radial (f s) * (1 + I (f s)) ≤ 2 * radial (f s) * G s := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      dsimp only [G]
      linarith only [hSs, hF]
    have hm1 : 1 ≤ M K s (f s) := hK.trans (M_ge (ha s) hs)
    have hP0 := P_nonneg (ha s)
    have hc_mP : cost (f s) ≤ M K s (f s) * P (f s) :=
      (c_le_P (ha s)).trans (le_mul_of_one_le_left hP0 hm1)
    have hdG_step1 : dG - 2 * radial (f s) * G s ≤ 601 * (M K s (f s) * P (f s)) := by
      have h1 : 2 * radial (f s) * (1 + I (f s)) =
          2 * radial (f s) * I (f s) + 2 * radial (f s) := by ring
      have h2 : 600 * M K s (f s) * P (f s) = 600 * (M K s (f s) * P (f s)) := by ring
      dsimp only [dG]
      linarith only [hrate, hdF, hrad_G, h1, h2, hc_mP]
    have hte : s * ee (f s) ≤ 12 * G s :=
      (tE_le h hr ha hS0 hS hs).trans (by linarith only [hG_IS])
    have hM_le : M K s (f s) ≤ (K + 1130) * Real.exp (Real.log (G s) / 2) :=
      M_le_half_exp (ha s) hs hK hG1 hte
    have hdG_step2 : dG - 2 * radial (f s) * G s ≤
        C₁ * Real.exp (Real.log (G s) / 2) * P (f s) := by
      have hMP := mul_le_mul_of_nonneg_right hM_le hP0
      have hC : C₁ * Real.exp (Real.log (G s) / 2) * P (f s) =
          601 * ((K + 1130) * Real.exp (Real.log (G s) / 2) * P (f s)) := by
        dsimp only [C₁]; ring
      linarith only [hdG_step1, hMP, hC]
    have hdQ : HasDerivAt Q (Q s * ((dG / G s - 2 * radial (f s)) / 2)) s := by
      dsimp only [Q]
      convert! (((hdG.log hGpos.ne').sub (hS s)).div_const 2).exp using 1
    have hQ_eq : Q s = Real.exp (-S s / 2) * Real.exp (Real.log (G s) / 2) := by
      dsimp only [Q]
      rw [← Real.exp_add]
      congr 1
      ring
    have hQ_dQ : Q s * ((dG / G s - 2 * radial (f s)) / 2) =
        Q s / (2 * G s) * (dG - 2 * radial (f s) * G s) := by
      field_simp
    have hQ_pos : 0 < Q s := Real.exp_pos _
    have hQ_le : Q s * ((dG / G s - 2 * radial (f s)) / 2) ≤
        (C₁ / 2) * (Real.exp (-S s / 2) * P (f s)) := by
      rw [hQ_dQ]
      have h1 : Q s / (2 * G s) * (dG - 2 * radial (f s) * G s) ≤
          Q s / (2 * G s) * (C₁ * Real.exp (Real.log (G s) / 2) * P (f s)) :=
        mul_le_mul_of_nonneg_left hdG_step2 (by positivity)
      have hsqG : Real.exp (Real.log (G s) / 2) * Real.exp (Real.log (G s) / 2) = G s := by
        rw [← Real.exp_add,
          show Real.log (G s) / 2 + Real.log (G s) / 2 = Real.log (G s) by ring,
          Real.exp_log hGpos]
      have h2 : Q s / (2 * G s) * (C₁ * Real.exp (Real.log (G s) / 2) * P (f s)) =
          (C₁ / 2) * (Real.exp (-S s / 2) * P (f s)) := by
        rw [hQ_eq]
        conv_lhs => lhs; rhs; rw [← hsqG]
        have hb_pos : 0 < Real.exp (Real.log (G s) / 2) := Real.exp_pos _
        field_simp
      linarith only [h1, h2]
    have hdE : HasDerivAt (fun u => Real.exp (-S u / 2))
        (Real.exp (-S s / 2) * (-radial (f s))) s := by
      convert! ((hS s).neg.div_const 2).exp using 1
      simp only [Pi.neg_apply]
      ring
    have hdEL : HasDerivAt (fun u => Real.exp (-S u / 2) * L (f u))
        (Real.exp (-S s / 2) * (dL (f s) - radial (f s) * L (f s))) s := by
      convert! hdE.mul (Growth.derivL h (ha s)) using 1
      ring
    have hdH : HasDerivAt H
        ((C₁ / 2) * (Real.exp (-S s / 2) * (dL (f s) - radial (f s) * L (f s))) -
          Q s * ((dG / G s - 2 * radial (f s)) / 2)) s := by
      dsimp only [H]
      exact (hdEL.const_mul (C₁ / 2)).sub hdQ
    have hP_step : (C₁ / 2) * (Real.exp (-S s / 2) * P (f s)) ≤
        (C₁ / 2) * (Real.exp (-S s / 2) * (dL (f s) - radial (f s) * L (f s))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (P_le (h.stays s) (ha s)) (Real.exp_pos _).le)
        (by linarith)
    exact ⟨_, hdH, by linarith only [hP_step, hQ_le]⟩
  let D : ℝ := Q 0 - (C₁ / 2) * L (f 0)
  have hD_pos : 0 < D := by
    have hQ0 : 0 < Q 0 := Real.exp_pos _
    have hL0 := L_nonpos (h.stays 0) (ha 0)
    dsimp only [D]
    nlinarith only [hQ0, hL0, hC1]
  refine ⟨D ^ 2, by positivity, ?_⟩
  intro t ht
  have hmono : H 0 ≤ H t := mono_of_rate (g := H) ht fun u hu => hH_deriv u hu.1
  have hH0 : H 0 = (C₁ / 2) * L (f 0) - Q 0 := by
    dsimp only [H]
    rw [hS0, neg_zero, zero_div, Real.exp_zero, one_mul]
  have hLt : (C₁ / 2) * (Real.exp (-S t / 2) * L (f t)) ≤ 0 := by
    have hL := L_nonpos (h.stays t) (ha t)
    have h1 : Real.exp (-S t / 2) * L (f t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
  have hQt_le : Q t ≤ D := by
    rw [hH0] at hmono
    dsimp only [H, D] at hmono ⊢
    linarith only [hmono, hLt]
  have hQt_pos : 0 < Q t := Real.exp_pos _
  have hQt_sq : Q t ^ 2 ≤ D ^ 2 := by nlinarith only [hQt_le, hQt_pos]
  have hG_pos : 0 < G t := by linarith [(hG_lb t ht).2]
  have hQ_sq_eq : Q t ^ 2 = G t * Real.exp (-S t) := by
    dsimp only [Q]
    rw [sq, ← Real.exp_add,
      show (Real.log (G t) - S t) / 2 + (Real.log (G t) - S t) / 2 =
        Real.log (G t) + -S t by ring,
      Real.exp_add, Real.exp_log hG_pos]
  have hG_le : G t ≤ D ^ 2 * Real.exp (S t) := by
    have h1 : G t * Real.exp (-S t) ≤ D ^ 2 := by linarith only [hQ_sq_eq, hQt_sq]
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (S t)).le
    rw [mul_assoc, ← Real.exp_add, show -S t + S t = 0 by ring, Real.exp_zero, mul_one] at h2
    exact h2
  have hI_le : 1 + I (f t) ≤ G t := by
    linarith only [(hG_lb t ht).1, S_nonneg hS0 hS ht]
  exact hI_le.trans hG_le

end Bianchi32.Growth

namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Filter

theorem support_growth (d : Data)
    (htiny : ∀ᶠ j : ℕ in atTop, ((2 + (j : ℝ)) ^ 5)⁻¹ ≤ |yy (orbit d.val j)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → 1 + I (orbit d.val t) ≤ C * Real.exp (Sclock d.val t) := by
  exact Growth.support_growth_path (orbit_path d.val)
    (Flight.r_pos d) (Flight.a_strict d) (Sclock_zero d.val) (derivSclock d.val) htiny

end Bianchi32
