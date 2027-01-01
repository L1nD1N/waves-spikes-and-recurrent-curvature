module
public import Bianchi32.ScatterModel

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

variable {q p : State} {i : Wall} {D V : ℝ}

theorem radius_bounds (h : Sector q) : 0 ≤ radius q ∧ radius q ≤ 1 := by
  rw [radius_eq h]
  exact ⟨sq_nonneg _,by
    linarith only [sphere h.1 h.2.1,sq_nonneg (zz q),Bsq_pos h.2.1,sq_nonneg (q 2)]⟩

theorem radius_formula (h : Sector q) :
    radius q = 1 - (vel q).m^2/12 - q 2^2 - Bsq q := by
  rw [radius_eq h]
  have hh := sphere h.1 h.2.1
  simp only [vel,ray,zz] at hh ⊢
  linarith

theorem scalar_bounds (i : Wall) (h : Sector q) :
    1 ≤ b i q ∧ b i q ≤ 6 ∧ |f i q| ≤ 6 ∧ |z i q| ≤ 2 := by
  have hw := widths h
  have hx := abs_le.mp (BianchiPast.coord _ h.1 0)
  have hz := abs_le.mp (BianchiPast.coord _ h.1 1)
  have hf := vel_bound h i
  cases i with
  | frame1 => exact ⟨le_rfl,by norm_num [b],hf,BianchiPast.coord _ h.1 _⟩
  | frame3 => exact ⟨le_rfl,by norm_num [b],hf,BianchiPast.coord _ h.1 _⟩
  | curvature =>
    have hp := width_pos h
    refine ⟨by rw [b]; linarith,hw.2,?_,?_⟩
    · rw [curvature_velocity h,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
      constructor <;> linarith
    · rw [z,←div_eq_mul_inv,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
      constructor <;> linarith

def factor : Wall → State → ℝ
  | .curvature, q => 12 * radius q * ((width q)⁻¹)^2
  | _, _ => 12

theorem factor_bounds (i : Wall) (h : Sector q) :
    0 ≤ factor i q ∧ factor i q ≤ 12 := by
  cases i with
  | frame1 | frame3 => norm_num [factor]
  | curvature =>
    have hr := radius_bounds h
    have hh := width_pos h
    rw [factor]
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) hr.1) (sq_nonneg _)
    · apply mul_le_of_le_one_right (mul_nonneg (by norm_num) hr.1) _ |>.trans
      · linarith
      · exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith [(widths h).1]))

theorem factor_pos (h : Sector q) (hr : i = .curvature → 0 < radius q) :
    0 < factor i q := by
  cases i with
  | frame1 | frame3 => norm_num [factor]
  | curvature =>
    have := width_pos h
    have := hr rfl
    rw [factor]
    positivity

theorem potential (i : Wall) (h : Sector q) :
    N i q = factor i q * tiny (coord i (walls q)) := by
  obtain ⟨hm,hb,he,_⟩ := exact_potentials h
  cases i with
  | frame1 => simp [N,factor,coord,walls,hm]
  | frame3 => simp [N,factor,coord,walls,hb]
  | curvature =>
    rw [N,factor,radius_factor h,he]
    simp only [coord,walls]
    ring

theorem N_bounds (i : Wall) (h : Sector q) : 0 ≤ N i q ∧ N i q ≤ 12 := by
  rw [potential i h]
  obtain ⟨hl,hu⟩ := factor_bounds i h
  exact ⟨mul_nonneg hl (tiny_pos _).le,
    (mul_le_of_le_one_right hl (tiny_le_one (floor h i))).trans hu⟩

theorem k_sq (i : Wall) (h : Sector q) : k i q ^ 2 = g i q :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (N_bounds i h).1)

theorem k_bounds (i : Wall) (h : Sector q) :
    |f i q| ≤ k i q ∧ k i q ≤ 8 := by
  have hn := N_bounds i h
  have hf := (scalar_bounds i h).2.2.1
  have hk : 0 ≤ k i q := Real.sqrt_nonneg _
  have hh := k_sq i h
  unfold g at hh
  have hf' := pow_le_pow_left₀ (abs_nonneg _) hf 2
  rw [sq_abs] at hf'
  exact ⟨le_of_sq_le_sq (by rw [sq_abs]; linarith only [hn,hh]) hk,
    le_of_sq_le_sq (by linarith only [hh,hn,hf']) (by norm_num)⟩

theorem curve_energy (h : Sector q) :
    g .curvature q = -4*z .curvature q*(1+z .curvature q) -
      12*TrueCurve.passive q*((width q)⁻¹)^2 := by
  have hp := width_pos h
  have hg := h.1.1
  unfold gauss at hg
  rw [g,curvature_velocity h,z,N]
  field_simp
  unfold width TrueCurve.passive Bsq
  linear_combination 4*hg

theorem amplitude (i : Wall) (h : Sector q) :
    0 ≤ alpha i ∧ alpha i ≤ 1 ∧ alpha i * k i q ≤ 1/2 ∧
    1 ≤ beta i ∧ beta i ≤ 3 := by
  cases i with
  | frame1 | frame3 => norm_num [alpha,beta]
  | curvature =>
    have hh := k_sq .curvature h
    rw [curve_energy h] at hh
    have hv : 0 ≤ 12*TrueCurve.passive q*((width q)⁻¹)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) (TrueCurve.passive_nonneg _)) (sq_nonneg _)
    have ht : k .curvature q ≤ 1 := le_of_sq_le_sq (by
      linarith only [hh,hv,sq_nonneg (2*z .curvature q+1)]) zero_le_one
    norm_num [alpha,beta]
    linarith

theorem velocity_coords (_hd : 0 ≤ V) (hq : Sector q) (hp : Sector p)
    (hv : ∀ j, |coord j (vel q)-coord j (vel p)| ≤ V) :
    Est V 2 (q 0) (p 0) ∧ Est V 2 (q 1) (p 1) := by
  have hm := abs_le.mp (hv .frame1)
  have hu := abs_le.mp (hv .frame3)
  simp only [vel,coord,ray] at hm hu
  refine ⟨⟨BianchiPast.coord _ hq.1 _,BianchiPast.coord _ hp.1 _,?_⟩,
    ⟨BianchiPast.coord _ hq.1 _,BianchiPast.coord _ hp.1 _,?_⟩⟩ <;>
    rw [abs_le] <;> constructor <;> linarith only [hm,hu,_hd]

theorem width_est (h : Est D 2 (q 0) (p 0)) (hd : 0 ≤ D) :
    Est D 6 (width q) (width p) := by
  simpa only [width,show (2:ℝ)+|4| = 6 by norm_num] using h.shift hd 4

theorem inverse_est (hq : Sector q) (hp : Sector p) (h : Est D 2 (q 0) (p 0))
    (hd : 0 ≤ D) : Est D 6 (width q)⁻¹ (width p)⁻¹ :=
  (width_est h hd).inv_unit hd (by linarith [(widths hq).1])
    (by linarith [(widths hp).1]) (by norm_num)

theorem scalar_est (i : Wall) (hd : 0 ≤ V) (hq : Sector q) (hp : Sector p)
    (hv : ∀ j, |coord j (vel q)-coord j (vel p)| ≤ V) :
    Est V 6 (b i q) (b i p) ∧ Est V 40 (f i q) (f i p) ∧ Est V 50 (z i q) (z i p) := by
  obtain ⟨hx,hz⟩ := velocity_coords hd hq hp hv
  have hf : Est V 40 (coord i (vel q)) (coord i (vel p)) :=
    ⟨by linarith [vel_bound hq i],by linarith [vel_bound hp i],by linarith only [hv i,hd]⟩
  have hb : Est V 6 1 1 := (Est.const hd 1).mono hd (by norm_num)
  cases i with
  | frame1 => exact ⟨hb,hf,hx.mono hd (by norm_num)⟩
  | frame3 => exact ⟨hb,hf,hz.mono hd (by norm_num)⟩
  | curvature =>
    have hw := inverse_est hq hp hx hd
    exact ⟨width_est hx hd,((Est.const hd 2).sub (hw.scale 6)).mono hd (by norm_num),
      ((hz.sub (Est.const hd 2)).mul hw).mono hd (by norm_num)⟩

theorem state_est (i : Wall) (hq : Sector q) (hp : Sector p) (hc : Close D q p) :
    Est D 10 (q 4^2) (p 4^2) ∧ Est D 20 (radius q) (radius p) ∧
    Est D 20000 (N i q) (N i p) ∧ Est D 30000 (g i q) (g i p) := by
  obtain ⟨hr,hb,_,ha,hρ⟩ := potentials hq hp hc
  have hx := (coordinate_est hq hp hc).1
  have hw := inverse_est hq hp hx hc.nonneg
  have hf := (scalar_est i hc.nonneg hq hp hc.dir).2.1
  have hn : Est D 10 (q 4^2) (p 4^2) := by
    have hh := (hρ.sub ha).mono hc.nonneg (show (5:ℝ)+4 ≤ 10 by norm_num)
    simpa only [radial,add_sub_cancel_right] using hh
  have hN : Est D 20000 (N i q) (N i p) := by
    cases i with
    | frame1 => exact (hr.scale 12).mono hc.nonneg (by norm_num)
    | frame3 => exact (hb.scale 12).mono hc.nonneg (by norm_num)
    | curvature => exact ((hn.scale 12).mul hw.sq).mono hc.nonneg (by norm_num)
  refine ⟨hn,?_,hN,(hf.sq.add hN).mono hc.nonneg (by norm_num)⟩
  simp only [radius,div_eq_inv_mul]
  exact ((hx.sq.scale (4:ℝ)⁻¹).add hn).mono hc.nonneg (by norm_num)

end Bianchi32.Scatter
