module
public import Bianchi32.Propagate
public import Bianchi32.FreeEntry

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber Set Transport
open scoped Topology

theorem coordinates_wave (p : ℝ) :
    height (wave p) = 1 ∧ X (wave p) = -2 * Real.sin p ∧
    Z (wave p) = Real.sqrt 3 * Real.cos p + Real.sin p := by
  obtain ⟨h,x,z,_⟩ := ray_components (-2*Real.sin p) (Real.sqrt 3*Real.cos p+Real.sin p)
  exact ⟨h,x,z⟩

theorem wave_cont (i : Wall) : Continuous (fun p => coord i (wave p)) := by
  cases i <;> simp only [wave,coord,ray] <;> fun_prop

theorem line_coord (i : Wall) (p q a h : ℝ) :
    coord i (line p q a h) = a * coord i (wave q) + (h-a) * coord i (wave p) := by
  cases i <;> rfl

theorem line_height (p q a h : ℝ) : height (line p q a h) = h := by
  rw [Transport.line,height_add _ _ (coordinates_wave _).1]
  have hr : height (mulW a (wave q)) = a * height (wave q) := by
    simp only [height,mulW]
    ring
  rw [hr,(coordinates_wave _).1]
  ring

theorem scaled_coord (i : Wall) (a : ℝ) (Y : W) :
    coord i (mulW a Y) = a * coord i Y := by cases i <;> rfl

theorem ray_unit {d : Data} {T p q a h L : ℝ} (hd : RayAt d T p q a h)
    (hl : Free.Above L (walls (orbit d.val 0))) :
    |orbit d.val 0 0 - X (wave p)| ≤ 6 * Free.tiny L ∧
    |orbit d.val 0 1 - Z (wave p)| ≤ 8 * Free.tiny L := by
  let w := orbit d.val 0
  have hs : BianchiPast.Sector w := Free.sector d 0
  obtain ⟨_,_,r,hr,hz,hsin⟩ := hd
  change zz w = _ at hz
  change Free.signedS w = _ at hsin
  have hh : Free.signedS w ^ 2 = ss w ^ 2 := by
    unfold Free.signedS
    split <;> ring
  have hw : r ^ 2 + Bsq w + w 2 ^ 2 = 1 := by
    have H := sphere hs.1 hs.2.1
    rw [←hh,hz,hsin] at H
    linear_combination H - (r * Real.cos p)^2 / 3 *
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)) - r^2 * (Real.sin_sq_add_cos_sq p)

  obtain ⟨hm,hu,_⟩ := Free.small hs hl
  have hr' : r ≤ 1 := by nlinarith only [hw,Bsq_pos hs.2.1,sq_nonneg (w 2)]
  have he : |r-1| ≤ 2 * Free.tiny L := by
    rw [abs_of_nonpos (by linarith)]
    nlinarith only [hw,hm,hu,mul_nonneg hr.le (sub_nonneg.mpr hr')]
  have herr := Free.signedS_close hs hl
  rw [hsin] at herr
  have bound (z : ℝ) (h : |z| ≤ 1) : |(r-1) * z| ≤ 2 * Free.tiny L := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans he
  have hx : |w 0 - -2 * Real.sin p| ≤ 6 * Free.tiny L := by
    have e := abs_le.mp (bound _ (Real.abs_sin_le_one p))
    have f := abs_le.mp herr
    rw [abs_le]
    constructor <;> linarith
  rw [(coordinates_wave p).2.1,(coordinates_wave p).2.2]
  refine ⟨hx,?_⟩
  have hc : |Real.sqrt 3 * ((r-1) * Real.cos p)| ≤ 4 * Free.tiny L := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_trans (mul_le_mul (show Real.sqrt 3 ≤ 2 by
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
      (bound _ (Real.abs_cos_le_one p)) (abs_nonneg _) (by norm_num))
    linarith
  change |w 1 - _| ≤ _
  rw [abs_le]
  unfold zz at hz
  constructor <;> linarith [abs_le.mp hx,abs_le.mp hc,Free.tiny_pos L]

theorem ray_limit {d : ℕ → Data} {T p q a h : ℕ → ℝ}
    {p₀ q₀ a₀ h₀ : ℝ} (ht : Tendsto T atTop atTop)
    (hp : Tendsto p atTop (𝓝 p₀)) (hq : Tendsto q atTop (𝓝 q₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hh : Tendsto h atTop (𝓝 h₀))
    (hd : ∀ n, RayAt (d n) (T n) (p n) (q n) (a n) (h n))
    (hi : Inside (line p₀ q₀ a₀ h₀)) : AtRay d T (line p₀ q₀ a₀ h₀) (wave p₀) := by
  obtain ⟨L,sc⟩ := scale_available ht
  have hw (i : Wall) : Tendsto (fun n => coord i (walls (orbit (d n).val 0)) / T n)
      atTop (𝓝 (coord i (line p₀ q₀ a₀ h₀))) := by
    rw [line_coord]
    refine ((ha.mul (((wave_cont i).tendsto _).comp hq)).add
      ((hh.sub ha).mul (((wave_cont i).tendsto _).comp hp))).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    rw [(hd n).1,scaled_coord,line_coord,mul_div_cancel_left₀ _ hn.ne']
    rfl
  have hL : Clear d L := by
    apply Free.eventually_walls
    intro i
    filter_upwards [ht.eventually (eventually_gt_atTop 0),
      sc.small.eventually_lt (hw i) (hi i)] with n hn he
    exact ((div_lt_div_iff_of_pos_right hn).mp he).le
  have hc : Tendsto (fun n => Free.tiny (L n)) atTop (𝓝 0) := by
    simpa only [Free.tiny,neg_mul,Function.comp_def] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (sc.cut.const_mul_atTop (by norm_num : (0:ℝ) < 2))
  refine ⟨hw,?_,?_⟩
  · have hx : Tendsto (fun n => X (wave (p n))) atTop (𝓝 (X (wave p₀))) := by
      simp only [(coordinates_wave _).2.1]
      exact ((Real.continuous_sin.tendsto p₀).comp hp).const_mul _
    exact Free.limit_diff hx (show Tendsto (fun n => 6 * Free.tiny (L n)) atTop (𝓝 0)
      by simpa using hc.const_mul 6) (hL.mono fun n hn => (ray_unit (hd n) hn).1)
  · have hz : Tendsto (fun n => Z (wave (p n))) atTop (𝓝 (Z (wave p₀))) := by
      simp only [(coordinates_wave _).2.2]
      exact (((Real.continuous_cos.tendsto p₀).comp hp).const_mul _).add ((Real.continuous_sin.tendsto p₀).comp hp)
    exact Free.limit_diff hz (show Tendsto (fun n => 8 * Free.tiny (L n)) atTop (𝓝 0)
      by simpa using hc.const_mul 8) (hL.mono fun n hn => (ray_unit (hd n) hn).2)

theorem height_hp (p : ℝ) : 0 < height (hp p 0) := by
  simp only [hp,height]
  nlinarith [sq_nonneg (p+1/2)]

theorem pos_cont {q l r δ : ℝ} (hl : 0 < l) (hr : r < 1) :
    Continuous (fun p : Icc l r => Aim.before q p δ) := by
  have hn : ∀ p : Icc l r, 1 - (p:ℝ)^2 ≠ 0 := by
    intro p
    have hu := p.property.2.trans_lt hr
    have hv := hl.trans_le p.property.1
    nlinarith
  have hn' : ∀ p : Icc l r, (p:ℝ) ≠ 0 := fun p => (hl.trans_le p.property.1).ne'
  simp only [Aim.before,Aim.hitM,Aim.hitV]
  exact ((continuous_const.div (continuous_const.sub (continuous_subtype_val.pow 2)) hn).min
    (continuous_const.div continuous_subtype_val hn')).sub continuous_const

theorem flight_cont {q l r δ C : ℝ} (hl : 0 < l) (hr : r < 1) :
    Continuous (fun p : Icc l r => height (mulW C (Aim.pos q p δ))) := by
  have hc : Continuous (fun p : Icc l r => Aim.before q p δ) := pos_cont hl hr
  simp only [height,mulW,Aim.pos,joint,hp]
  fun_prop

theorem unit_slopes (p : ℝ) :
    X (unitDir (hp p 0)) + 2 * Z (unitDir (hp p 0)) = Aim.dirM p ∧
    2 + 2 * X (unitDir (hp p 0)) = Aim.dirV p := by
  have hn := (height_hp p).ne'
  generalize he : hp p 0 = y at hn
  simp only [unitDir,Aim.dirM,Aim.dirV,he,X,Z,mulW]
  constructor
  · field_simp
    ring
  · field_simp
    unfold height
    ring

end Bianchi32.Flight
