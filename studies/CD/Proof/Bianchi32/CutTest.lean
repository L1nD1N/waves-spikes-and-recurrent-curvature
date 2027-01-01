module
public import Bianchi32.FirstCut

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric Lane
open scoped Topology

variable {f : ℝ → State} {t : ℝ}

theorem cut_slopes (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) (hc : CutAt f t) :
    frame.slope (f t) < -3/4 ∧ curve.slope (f t) < -3/4 :=
  ⟨frame.stays_negative h ha hr hc.1.le hi.2.2.1 (fun _ hw => (cut_bounds hc hw).1),
   curve.stays_negative h ha hr hc.1.le hi.2.2.2 (fun _ hw => (cut_bounds hc hw).2)⟩

theorem cut_order (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) (hc : CutAt f t) :
    (16 * (mm (f 0)-edge) < vv (f 0)-edge → mm (f t) < vv (f t)) ∧
    (16 * (vv (f 0)-edge) < mm (f 0)-edge → vv (f t) < mm (f t)) := by
  obtain ⟨hm1,hm2⟩ := frame.travel h ha hr hc.1.le hi.2.2.1 (fun _ hw => (cut_bounds hc hw).1)
  obtain ⟨hv1,hv2⟩ := curve.travel h ha hr hc.1.le hi.2.2.2 (fun _ hw => (cut_bounds hc hw).2)
  simp only [logWall] at hm1 hm2 hv1 hv2
  obtain ⟨hem,hev⟩ := cut_bounds hc (right_mem_Icc.mpr hc.1.le)
  constructor <;> intro ho <;> linarith [hc.1]

theorem cut_simultaneous (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) (hc : CutAt f t) (he : mm (f t) = vv (f t)) :
    1/16 < strength (f t) := by
  have hc' := hc.2.1
  unfold level at hc'
  rw [←he,min_self,sub_eq_zero] at hc'
  have hex : Real.exp (-2*edge) = (1:ℝ)/8 := by
    rw [edge,show (-2:ℝ)*(Real.log 8 / 2) = -Real.log 8 by ring,Real.exp_neg,
      Real.exp_log (by norm_num : (0:ℝ)<8),one_div]
  have hr' : f t 2 ^ 2 = 1/8 := by
    have hh := frame.size_exp (ha t) (hr t)
    simpa only [size,logWall,hc',hex] using hh
  have he' : ee (f t) = 1/8 := by
    have hh := curve.size_exp (ha t) (hr t)
    simpa only [size,logWall,←he,hc',hex] using hh
  have hs := (cut_slopes h ha hr hi hc).2
  change 2 + 2*f t 0 < -3/4 at hs
  have hm := mixed (h.stays t) (ha t)
  have hu : 11/16 < ss (f t) * hh (f t) := by linarith
  have hw : (ss (f t)*hh (f t))^2 ≤ ss (f t)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by linarith [hsq (ha t)])
  have hk : (1:ℝ)/4 < ss (f t)^2 := by
    nlinarith only [hu,hw,sq_nonneg (ss (f t)*hh (f t)-11/16)]
  have heq : strength (f t)^2 = ss (f t)^2 / 64 := by
    rw [strength,sq_abs,mul_pow,←s_norm (ha t),hr',he']
    ring
  have hp : 0 ≤ strength (f t) := abs_nonneg _
  nlinarith only [heq,hp,hk]

lemma right_decrease {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a t) (ha : a < 0) :
    ∀ᶠ s in 𝓝[>] t, g s < g t := by
  have hh := ((hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE t)).eventually
    (gt_mem_nhds ha))
  filter_upwards [hh,self_mem_nhdsWithin] with s hst hi
  have ht : t < s := hi
  change slope g t s < 0 at hst
  rw [slope_def_field] at hst
  have hh := (div_lt_iff₀ (sub_pos.mpr ht)).mp hst
  linarith

theorem cut_crossing (h : Path f) (ha : ∀ s, 0 < f s 5) (hr : ∀ s, 0 < f s 2)
    (hi : start (f 0)) (hc : CutAt f t) :
    ∀ᶠ s in 𝓝[>] t, level (f s) < 0 := by
  obtain ⟨hm,hv⟩ := cut_slopes h ha hr hi hc
  have hm' : dm (f t) < 0 :=
    (frame.speed_bound (h.stays t) (ha t)).2.1.trans_lt (by linarith)
  have hv' : dv (f t) < 0 :=
    (curve.speed_bound (h.stays t) (ha t)).2.1.trans_lt (by linarith)
  filter_upwards [right_decrease (derivM h (hr t)) hm',
    right_decrease (derivV h (ha t)) hv'] with s hs hv
  have hl := hc.2.1
  unfold level at hl ⊢
  apply sub_neg.mpr
  rw [←sub_eq_zero.mp hl]
  exact lt_min ((min_le_left _ _).trans_lt hs) ((min_le_right _ _).trans_lt hv)

end Bianchi32

