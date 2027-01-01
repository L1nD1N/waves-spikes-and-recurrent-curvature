module
public import Bianchi32.FreeChainBase

@[expose] public section
noncomputable section
namespace Bianchi32.Occ.Hit
open BianchiZero BianchiPast BianchiAttractor Set Filter
open scoped Topology Real

/-! A finite angular cover for every forbidden affine shear test. The
centers and the linear bound are independent of scale. A local inverse
bound follows from the secant limit at each simple zero. -/

inductive Check
  | speed (i : Wall)
  | first
  | regular

def Check.eval : Check → State → ℝ
  | .speed i, q => coord i (Free.vel q)
  | .first, q => q 0
  | .regular, q => q 0 + 8/5

def Check.coeff : Check → ℝ × ℝ × ℝ
  | .speed .frame1 => (0,2*√3,0)
  | .speed .frame3 => (3,-√3,0)
  | .speed .curvature => (-4,0,2)
  | .first => (-2,0,0)
  | .regular => (-2,0,8/5)

def Check.value (i : Check) (p : ℝ) :=
  i.coeff.1 * Real.sin p + i.coeff.2.1 * Real.cos p + i.coeff.2.2

private theorem coeff_gap (i : Check) :
    i.coeff.2.2^2 < i.coeff.1^2 + i.coeff.2.1^2 := by
  cases i with
  | speed i =>
    cases i <;> simp only [Check.coeff] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  | first => norm_num [Check.coeff]
  | regular => norm_num [Check.coeff]

theorem simple (i : Check) (p : ℝ) :
    ∃ r : ℝ, HasDerivAt i.value r p ∧ (i.value p = 0 → r ≠ 0) := by
  let a := i.coeff.1
  let b := i.coeff.2.1
  let c := i.coeff.2.2
  refine ⟨_,(((Real.hasDerivAt_sin p).const_mul a).add
    ((Real.hasDerivAt_cos p).const_mul b)).add_const c,?_⟩
  intro h h'
  have he : (a*Real.sin p+b*Real.cos p)^2 + (a*Real.cos p+b*(-Real.sin p))^2 = a^2+b^2 := by
    linear_combination (a^2+b^2)*Real.sin_sq_add_cos_sq p
  have hh : a*Real.sin p+b*Real.cos p = -c := eq_neg_of_add_eq_zero_left h
  rw [hh,h',neg_sq,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  exact (coeff_gap i).ne he

private theorem local_bound {f : ℝ → ℝ} {x r : ℝ}
    (hd : HasDerivAt f r x) (h : f x = 0 → r ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, |y-x| ≤ K*|f y| := by
  by_cases hx : f x = 0
  · have hr := abs_pos.mpr (h hx)
    have hu := hd.tendsto_slope.abs.eventually (lt_mem_nhds (show |r|/2 < |r| by linarith))
    refine ⟨2/|r|,by positivity,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp hu] with y hy
    by_cases hxy : y = x
    · subst y
      simp [hx]
    have hs : |r|/2 < |slope f x y| := hy hxy
    rw [slope_def_field,hx,sub_zero,abs_div,lt_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))] at hs
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    linarith
  · have hf := abs_pos.mpr hx
    have hu := hd.continuousAt.tendsto.abs.eventually
      (lt_mem_nhds (show |f x|/2 < |f x| by linarith))
    refine ⟨2/|f x|,by positivity,?_⟩
    filter_upwards [hu,Metric.ball_mem_nhds x zero_lt_one] with y hy hy'
    rw [Metric.mem_ball,Real.dist_eq] at hy'
    rw [div_mul_eq_mul_div,le_div_iff₀ hf]
    linarith [mul_lt_mul_of_pos_right hy' hf]

open scoped Classical in
private theorem common_local (x : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, ∀ i : Check, |y-x| ≤ K * |i.value y| := by
  let F : Finset Check :=
    {.speed .frame1,.speed .frame3,.speed .curvature,.first,.regular}
  have hall (i : Check) : i ∈ F := by
    cases i with
    | speed i => cases i <;> simp [F]
    | first => simp [F]
    | regular => simp [F]
  have h (i : Check) : ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝 x, |y-x| ≤ K*|i.value y| := by
    obtain ⟨r,hd,hs⟩ := simple i x
    exact local_bound hd hs
  choose K hk hu using h
  have hh := F.eventually_all.mpr (fun i _ => hu i)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hh
  have hn := Finset.sum_nonneg (s := F) (fun i _ => (hk i).le)
  refine ⟨1 + ∑ i ∈ F, K i,by linarith,U,ho,hx,?_⟩
  intro y hy i
  have hi := Finset.single_le_sum (f := K) (fun j _ => (hk j).le) (hall i)
  exact (hU hy i (hall i)).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- The same finite set covers all five tests. -/
theorem finite_net :
    ∃ (Z : Finset ℝ) (K : ℝ), 0 < K ∧ ∀ p : ℝ, |p| ≤ π →
      ∀ i : Check, ∃ c ∈ Z, |p-c| ≤ K * |i.value p| := by
  choose K hK U ho hm hh using common_local
  have hs : Icc (-π) π ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,hm x⟩
  obtain ⟨Z,hZ⟩ := isCompact_Icc.elim_finite_subcover U ho hs
  have hn := Finset.sum_nonneg (s := Z) (fun i _ => (hK i).le)
  refine ⟨Z,1 + ∑ x ∈ Z, K x,by linarith,?_⟩
  intro p hp i
  obtain ⟨x,hx,hxp⟩ := mem_iUnion₂.mp (hZ (abs_le.mp hp))
  have hl := Finset.single_le_sum (f := K) (fun j _ => (hK j).le) hx
  exact ⟨x,hx,(hh x p hxp i).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

end Bianchi32.Occ.Hit
