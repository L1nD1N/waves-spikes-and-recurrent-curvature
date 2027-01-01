module
public import Bianchi32.LogWalls
public import Bianchi32.Lorentz

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor

/-! Exact support function and travel time estimates on an expanding orbit. -/
def walls (q : State) : W := ⟨mm q, uu q, vv q⟩
def I (q : State) : ℝ := (2-q 1)*mm q/6 + ll q/2 + (1+q 0)*uu q/6
def cost (q : State) : ℝ := q 2^2 + q 3^2 + radial q
def defectRate (q : State) : ℝ :=
  -(q 2^2+q 5^2/6)*mm q - (q 3^2+4*q 5^2/3)*uu q - radial q*vv q +
  cost q - radial q*(6+q 0-q 1)/3 + (1+q 0)*ee q/3

variable {q : State} {f : ℝ → State} {t : ℝ}

theorem exact_support (q : State) : I q = gram (walls q) (ray (q 0) (q 1)) := by
  rw [support_formula]
  simp only [walls, I, vv]
  ring

theorem walls_nonneg (hs : q ∈ space) (hr : 0 < q 2) (ha : 0 < q 5) :
    0 ≤ mm q ∧ 0 ≤ uu q ∧ 0 ≤ vv q := by
  have hg := hs.1
  unfold gauss at hg
  have hb : Bsq q ≤ 1 := by
    unfold Bsq
    nlinarith only [hg, sq_nonneg (q 0 + q 1), sq_nonneg (q 1), sq_nonneg (q 0),
      sq_nonneg (q 2), sq_nonneg (q 4)]
  have hr1 : q 2 ≤ 1 := by
    nlinarith only [hr,hg, sq_nonneg (q 0 + q 1), sq_nonneg (q 1), sq_nonneg (q 0),
      sq_nonneg (q 3),sq_nonneg (q 4),sq_nonneg (q 5)]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hr.le hr1),
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (Bsq_pos ha).le hb)) (by norm_num), ?_⟩
  have hl := Real.log_le_log (by positivity : 0 < q 5^2)
    (show q 5^2 ≤ Bsq q by unfold Bsq; linarith [sq_nonneg (q 3)])
  rw [Real.log_pow] at hl
  unfold vv ll uu
  norm_num at hl
  linarith

theorem support_lower (hs : q ∈ space) (hr : 0 < q 2) (ha : 0 < q 5) :
    ll q/3 + (2-q 1)*mm q/6 ≤ I q := by
  obtain ⟨_,hu,hv⟩ := walls_nonneg hs hr ha
  have hx := (abs_le.mp (BianchiPast.coord q hs 0)).1
  unfold vv at hv
  unfold I
  nlinarith only [hv, mul_le_mul_of_nonneg_right hx hu]

theorem rate_upper (hs : q ∈ space) (hr : 0 < q 2) (ha : 0 < q 5) :
    defectRate q ≤ cost q + ee q := by
  obtain ⟨hm,hu,hv⟩ := walls_nonneg hs hr ha
  have hx := abs_le.mp (BianchiPast.coord q hs 0)
  have hz := abs_le.mp (BianchiPast.coord q hs 1)
  have hρ : 0 ≤ radial q := by unfold radial; positivity
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le
  have h1 : 0 ≤ (q 2^2+q 5^2/6)*mm q := by positivity
  have h2 : 0 ≤ (q 3^2+4*q 5^2/3)*uu q := by positivity
  have h3 := mul_nonneg hρ hv
  have h4 := mul_nonneg hρ (by linarith : 0 ≤ 6+q 0-q 1)
  unfold defectRate
  linarith only [h1,h2,h3,h4,mul_le_mul_of_nonneg_right hx.2 he]

theorem support_rate (hs : q ∈ space) :
    ((-field q 1)*mm q + (2-q 1)*dm q)/6 + dl q/2 +
      ((field q 0)*uu q + (1+q 0)*du q)/6 =
        2*radial q*I q + defectRate q := by
  have hg := hs.1
  unfold gauss at hg
  simp [defectRate,I,cost,dm,dl,du,vv,field,radial]
  linear_combination -hg/3

theorem derivI (h : Path f) (hr : 0 < f t 2) (ha : 0 < f t 5) :
    HasDerivAt (fun s => I (f s)) (2*radial (f t)*I (f t) + defectRate (f t)) t := by
  rw [←support_rate (h.stays t)]
  exact (((((h.at_i t 1).const_sub 2).mul (derivM h hr)).div_const 6).add
      ((derivL h ha).div_const 2)).add ((((h.at_i t 0).const_add 1).mul
          (derivU h ha)).div_const 6)

theorem weighted_support {S : ℝ → ℝ} (h : Path f) (hr : 0 < f t 2) (ha : 0 < f t 5)
    (hS : HasDerivAt S (2*radial (f t)) t) :
    ∃ D, HasDerivAt (fun s => Real.exp (-S s) * I (f s)) D t ∧
      D ≤ Real.exp (-S t) * (cost (f t) + ee (f t)) := by
  refine ⟨_, hS.neg.exp.mul (derivI h hr ha), ?_⟩
  convert! mul_le_mul_of_nonneg_left (rate_upper (h.stays t) hr ha)
    (Real.exp_pos (-S t)).le using 1
  simp
  ring

theorem clock {S : ℝ → ℝ} (h : Path f) (hr : 0 < f t 2) (ha : 0 < f t 5)
    (hS : HasDerivAt S (2*radial (f t)) t) :
    HasDerivAt (fun s => mm (f s) + 2 * ll (f s) + 3 * S s) (4 + f t 0) t ∧
    2 ≤ 4 + f t 0 ∧ 4 + f t 0 ≤ 6 := by
  have hx := abs_le.mp (BianchiPast.coord (f t) (h.stays t) 0)
  refine ⟨?_,by linarith, by linarith⟩
  convert! ((derivM h hr).add ((derivL h ha).const_mul 2)).add (hS.const_mul 3) using 1
  unfold dm dl
  ring

end Bianchi32

