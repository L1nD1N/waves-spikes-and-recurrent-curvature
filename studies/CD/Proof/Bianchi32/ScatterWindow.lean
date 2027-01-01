module
public import Bianchi32.ScatterRemote

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Flight.TrueFrame
open BianchiPast (Sector)
open scoped Topology

/-! Scale bookkeeping for the quantitative scattering map. L is the
active cut, M a common observation time, H the passive floor and B an
inverse margin. A single remote exponential pays for all uses of the
rough pair estimate, including the clock correction. -/

abbrev pt (d : Data) (t : ℝ) := orbit d.val t

def reserve (H M B : ℝ) := 10^30 * B^30 * (1+M)^2 * tiny H

structure Scale (L H M B : ℝ) : Prop where
  level : 0 ≤ L
  inverse : 1 ≤ B
  long : B * (2*L + 100*B) ≤ M
  small : 100*B^2*tiny L ≤ 1
  remote : reserve H M B * Real.exp (170*M) ≤ tiny L

structure Window (d : Data) (i : Wall) (L H M B : ℝ) : Prop extends Scale L H M B where
  active : coord i (walls (pt d 0)) = L
  far : Far i (H + 12*M) (pt d 0)
  incident : 4 ≤ -B*f i (pt d 0)
  regular : i = .curvature → 16 ≤ B*|g i (pt d 0)-1/4|

variable {q p : State} {i : Wall} {d e : Data} {L H M B D t : ℝ}

namespace Scale

variable (s : Scale L H M B)
include s

theorem pos : 0 < B := zero_lt_one.trans_le s.inverse

theorem horizon : 0 ≤ M :=
  le_trans (by have := s.level; have := s.pos; positivity) s.long

theorem exp_ge : 1 ≤ Real.exp (170*M) :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) s.horizon)

theorem reserve_bound {c u : ℝ} {j : ℕ} (_hc : 0 ≤ c) (hc' : c ≤ 10^30)
    (hj : j ≤ 30) (hu : 0 ≤ u) (hu' : u ≤ (1+M)^2) :
    c * B^j * u * tiny H ≤ reserve H M B := by
  have := s.pos
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hc' (pow_le_pow_right₀ s.inverse hj) (by positivity) (by norm_num))
    hu' hu (by positivity)) (tiny_pos _).le

theorem reserve_le : reserve H M B ≤ tiny L := by
  have hh : 0 ≤ reserve H M B := by unfold reserve; have := tiny_pos H; positivity
  exact (le_mul_of_one_le_right hh s.exp_ge).trans s.remote

theorem absorb {A x y : ℝ} (hd : 0 ≤ D) (ha : A ≤ reserve H M B)
    (hh : Est (Real.exp (170*M)*D) A x y) : Est D (tiny L) x y := by
  apply hh.change (ha.trans s.reserve_le)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans s.remote) hd

theorem short (ht : t ∈ Icc 0 M) : t ≤ (1+M)^2 := by
  linarith only [ht.2,s.horizon,sq_nonneg M]

theorem drift_reserve (ht : t ∈ Icc 0 M) :
    100000000*tiny H*t ≤ reserve H M B := by
  simpa only [pow_zero,mul_one,mul_right_comm (100000000:ℝ) t (tiny H)] using
    s.reserve_bound (c := 100000000) (j := 0) (by norm_num) (by norm_num) (by decide)
      ht.1 (s.short ht)

theorem floor_le : tiny H ≤ tiny L := by
  have h := s.reserve_bound (c := 1) (j := 0) (u := 1)
    (by norm_num) (by norm_num) (by decide) zero_le_one (one_le_pow₀ (by linarith [s.horizon]))
  simpa only [pow_zero,one_mul] using h.trans s.reserve_le

theorem small_sq : B^2 * tiny L ≤ 1 := by
  linarith only [s.small]

theorem small_lin : B * tiny L ≤ 1 := by
  linarith only [s.small_sq,mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ s.inverse (show 1 ≤ 2 by decide)) (tiny_pos L).le]

end Scale

theorem increment {x x' : ℝ → ℝ} {A : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (x' s) s)
    (ha : ∀ s ∈ Icc 0 t, |x' s| ≤ A) : |x t - x 0| ≤ A*t := by
  rcases ht.eq_or_lt with h|h
  · subst t; simp
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope x x' h (HasDerivAt.continuousOn hx)
    (fun s hs => hx s (Ioo_subset_Icc_self hs))
  rw [sub_zero,eq_div_iff h.ne'] at he
  rw [←he,abs_mul,abs_of_pos h]
  exact mul_le_mul_of_nonneg_right (ha s (Ioo_subset_Icc_self hs)) ht

theorem increment_est {x x' y y' : ℝ → ℝ} {A : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Icc 0 t, HasDerivAt x (x' s) s)
    (hy : ∀ s ∈ Icc 0 t, HasDerivAt y (y' s) s)
    (ha : ∀ s ∈ Icc 0 t, Est D A (x' s) (y' s)) :
    Est D (A*t) (x t - x 0) (y t - y 0) := by
  refine ⟨increment ht hx (fun s hs => (ha s hs).left),
    increment ht hy (fun s hs => (ha s hs).right),?_⟩
  have hh := increment ht (fun s hs => (hx s hs).sub (hy s hs))
    (fun s hs => (ha s hs).lip)
  simp only [Pi.sub_apply] at hh
  rw [sub_sub_sub_comm,mul_right_comm]
  exact hh

namespace Window
variable (w : Window d i L H M B)
include w

theorem distant_at (ht : t ∈ Icc 0 M) : Far i H (pt d t) := by
  intro j hj
  have h := (abs_le.mp (Flight.wall_change d j t)).1
  rw [abs_of_nonneg ht.1] at h
  linarith only [w.far j hj,h,ht.2]

theorem g_drift (v : Window e i L H M B) (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (100000000*tiny H*t)
      (g i (pt d t)-g i (pt d 0)) (g i (pt e t)-g i (pt e 0)) := by
  refine increment_est ht.1 (fun s _ => g_deriv i d s) (fun s _ => g_deriv i e s) ?_
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  exact energy_defect (sector d s) (sector e s) (w.distant_at hs') (v.distant_at hs') (hc s hs')

theorem z_drift (v : Window e i L H M B) (hc : Together d e M D) (ht : t ∈ Icc 0 M) :
    Est D (100000000*tiny H*t)
      (z i (pt d t)-z i (pt d 0)) (z i (pt e t)-z i (pt e 0)) := by
  refine increment_est ht.1 (fun s _ => z_deriv i d s) (fun s _ => z_deriv i e s) ?_
  intro s hs
  have hs' := Icc_subset_Icc_right ht.2 hs
  have hh := defects (sector d s) (sector e s) (w.distant_at hs') (v.distant_at hs') (hc s hs')
  exact hh.2.1.mono (hc s hs').nonneg (by linarith only [tiny_pos H])

theorem g_change (ht : t ∈ Icc 0 M) : |g i (pt d t)-g i (pt d 0)| ≤ tiny L := by
  have h : Together d d M 0 := fun _ _ => ⟨fun _ => by simp,fun _ => by simp⟩
  exact (w.g_drift w h ht).left.trans
    ((w.toScale.drift_reserve ht).trans w.toScale.reserve_le)

theorem k_lower (ht : t ∈ Icc 0 M) : 2 ≤ B * k i (pt d t) := by
  have hp := w.toScale.pos
  have hh : 0 ≤ B * k i (pt d t) := mul_nonneg hp.le (Real.sqrt_nonneg _)
  apply le_of_sq_le_sq _ hh
  have h0 := pow_le_pow_left₀ (by norm_num) w.incident 2
  rw [mul_pow,neg_sq] at h0
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (w.g_change ht)).1 (sq_nonneg B)
  have h2 := mul_nonneg (sq_nonneg B) (N_bounds i (sector d 0)).1
  rw [mul_pow,k_sq i (sector d t)]
  unfold g at h1 ⊢
  linarith only [h0,h1,h2,w.toScale.small_sq]

theorem k_pos (ht : t ∈ Icc 0 M) : 0 < k i (pt d t) :=
  pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (w.k_lower ht)) w.toScale.pos.le

theorem start : (0:ℝ) ∈ Icc 0 M := ⟨le_rfl,w.toScale.horizon⟩

theorem stop : M ∈ Icc 0 M := ⟨w.toScale.horizon,le_rfl⟩

theorem incident_neg : f i (pt d 0) < 0 :=
  neg_of_mul_pos_right (lt_of_lt_of_le (by norm_num) w.incident)
    (neg_nonpos.mpr w.toScale.pos.le)

theorem radius_lower (ht : t ∈ Icc 0 M) (hi : i = .curvature) :
    1 ≤ B^2 * radius (pt d t) := by
  subst i
  have hp := w.toScale.pos
  have hb := w.inverse
  let q := pt d t
  have hq : Sector q := sector d t
  have hw := widths hq
  have hw' := width_pos hq
  by_contra! hsmall
  have hn : B^2*q 4^2 < 1 := by
    change B^2 * (q 0^2 / 4 + q 4^2) < 1 at hsmall
    linarith only [hsmall,mul_nonneg (sq_nonneg B) (sq_nonneg (q 0))]
  have hx : B*|q 0| ≤ 2 := by
    change B^2 * (q 0^2 / 4 + q 4^2) < 1 at hsmall
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_abs]
    linarith only [hsmall,mul_nonneg (sq_nonneg B) (sq_nonneg (q 4))]
  have hN : B*N .curvature q ≤ 3 := by
    rw [N]
    field_simp
    have hu := mul_le_mul_of_nonneg_right
      (show B ≤ B^2 by nlinarith only [hb]) (sq_nonneg (q 4))
    nlinarith only [hn,hu,hw.1]
  have hf : B*|f .curvature q-1/2| ≤ 2 := by
    rw [show f .curvature q - 1/2 = (3/2)*q 0 / width q by
      rw [curvature_velocity hq]; field_simp; unfold width; ring]
    rw [abs_div,abs_of_pos hw',abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3/2),←mul_div_assoc,
      div_le_iff₀ hw']
    linarith only [hw.1,hx]
  have hk : k .curvature q ≤ 1 := by
    have h := (amplitude .curvature hq).2.2.1
    rw [alpha] at h
    linarith
  have hf' : |f .curvature q+1/2| ≤ 2 := by
    exact (abs_add_le _ _).trans (by
      rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith only [hk,(k_bounds .curvature hq).1])
  have hg : B*|g .curvature q-1/4| ≤ 7 := by
    rw [show g .curvature q-1/4 =
      (f .curvature q-1/2)*(f .curvature q+1/2)+N .curvature q by unfold g; ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hp.le).trans
    rw [abs_mul,abs_of_nonneg (N_bounds .curvature hq).1]
    linarith only [hf,hN,mul_le_mul_of_nonneg_left hf'
      (mul_nonneg hp.le (abs_nonneg (f .curvature q-1/2)))]
  have he := mul_le_mul_of_nonneg_left
    (abs_sub_le (g .curvature (pt d 0)) (g .curvature q) (1/4)) hp.le
  rw [abs_sub_comm (g .curvature (pt d 0)) (g .curvature q)] at he
  linarith only [he,w.regular rfl,hg,w.toScale.small_lin,
    mul_le_mul_of_nonneg_left (w.g_change ht) hp.le]

end Window
end Bianchi32.Scatter
