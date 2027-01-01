module
public import Repeated.Visits

@[expose] public section
noncomputable section
namespace Repeated
open BianchiZero BianchiPast BianchiAttractor Bianchi32
open Set Filter MeasureTheory Metric
open scoped Topology

/-! Exact positive crossings along a single orbit. A fixed neighborhood
of either signed center has first component of the vector field above
one. The uniform speed bound on the compact state space gives enough
time in that neighborhood to reach the section. -/

variable {x : Vec} {q : State}

theorem visitCenter_transverse
    (hs : q = visitCenter ∨ q = Bianchi51.flip visitCenter) :
    q 0 = -1 ∧ q 1 < 1 ∧ 1 < field q 0 := by
  rcases hs with rfl | rfl <;>
    norm_num [Bianchi51.flip,visitCenter,field,radial,mul_pow,div_pow,Real.sq_sqrt]

private theorem speed_bound (x : Vec) :
    ∃ C : ℝ, 0 < C ∧ ∀ t s : ℝ, dist (orbit x t) (orbit x s) ≤ C * |t - s| := by
  obtain ⟨C,hC⟩ := space_compact.exists_bound_of_continuousOn field_smooth.continuous.continuousOn
  refine ⟨|C|+1,by positivity,fun t s => ?_⟩
  rw [dist_eq_norm,← Real.norm_eq_abs (t - s)]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := orbit x) (f' := fun a => field (orbit x a))
    (fun a _ => ((orbit_path x).ode a).hasDerivWithinAt)
    (fun a _ => by linarith [hC _ ((orbit_path x).stays a), le_abs_self C])
    (mem_univ s) (mem_univ t)

private theorem straddle {s r : ℝ} (hr : 0 < r)
    (ha : |orbit x s 0 - (-1)| < r)
    (hv : ∀ t ∈ Icc (s-r) (s+r), 1 < field (orbit x t) 0) :
    ∃ t ∈ Icc (s-r) (s+r), orbit x t 0 = -1 := by
  let g (t : ℝ) := orbit x t 0 - t
  have hm : MonotoneOn g (Icc (s-r) (s+r)) := by
    intro a ha b hb hab
    refine Growth.mono_of_rate hab ?_
    intro t ht
    have hh := hv t ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
    exact ⟨_,((orbit_path x).at_i t 0).sub (hasDerivAt_id' t),sub_nonneg.mpr hh.le⟩
  have h : s-r ≤ s+r := by linarith
  have hs : s ∈ Icc (s-r) (s+r) := ⟨by linarith, by linarith⟩
  have hlo := hm (left_mem_Icc.mpr h) hs hs.1
  have hhi := hm hs (right_mem_Icc.mpr h) hs.2
  unfold g at hlo hhi
  have hc : Continuous (fun t => orbit x t 0) :=
    (continuous_apply _).comp (orbit_path x).cont
  rcases abs_lt.mp ha with ⟨hal,hau⟩
  exact intermediate_value_Icc h hc.continuousOn
    (show (-1:ℝ) ∈ Icc (orbit x (s-r) 0) (orbit x (s+r) 0)
     from ⟨by linarith,by linarith⟩)

/-- Every neighborhood of the limit contains true positive crossings
at arbitrarily late times in the original Hubble clock. -/
theorem crossing_near {T : ℕ → ℝ} (hT : Tendsto T atTop atTop)
    (ht : Tendsto (fun j => orbit x (T j)) atTop (𝓝 q))
    (hs : q = visitCenter ∨ q = Bianchi51.flip visitCenter)
    (A : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, A ≤ t ∧ orbit x t 0 = -1 ∧ 0 < field (orbit x t) 0 ∧
      orbit x t 1 ≤ 1 ∧ dist (orbit x t) q < ε := by
  obtain ⟨h0,h1,hv⟩ := visitCenter_transverse hs
  have hc : Continuous (fun z : State => field z 0) :=
    (continuous_apply _).comp field_smooth.continuous
  have hu : ∀ᶠ z in 𝓝 q, 1 < field z 0 ∧ z 1 < 1 ∧ dist z q < ε :=
    (hc.continuousAt.eventually (lt_mem_nhds hv)).and
      (((show Continuous (fun z : State => z 1) from continuous_apply 1).continuousAt.eventually
        (gt_mem_nhds h1)).and (ball_mem_nhds q he))
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hu
  obtain ⟨C,hC,hb⟩ := speed_bound x
  let r := δ/2/C
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨j,hj,hnear⟩ := ((hT.eventually (eventually_ge_atTop (A+r))).and
    (ht.eventually (ball_mem_nhds q (lt_min (half_pos hδ) hr)))).exists
  obtain ⟨hδ',hr'⟩ := lt_min_iff.mp (mem_ball.mp hnear)
  have hevery (t : ℝ) (ht' : t ∈ Icc (T j-r) (T j+r)) :
      1 < field (orbit x t) 0 ∧ orbit x t 1 < 1 ∧ dist (orbit x t) q < ε := by
    have hdist : |t - T j| ≤ r :=
      abs_le.mpr ⟨by linarith [ht'.1],by linarith [ht'.2]⟩
    have hsmall := (le_div_iff₀' hC).mp hdist
    apply hd
    rw [mem_ball]
    linarith only [dist_triangle (orbit x t) (orbit x (T j)) q, hb t (T j), hsmall, hδ']
  have ha := (dist_le_pi_dist (orbit x (T j)) q 0).trans_lt hr'
  rw [Real.dist_eq,h0] at ha
  obtain ⟨t,ht',heq⟩ := straddle hr ha (fun t h => (hevery t h).1)
  obtain ⟨hlo,hup,hclose⟩ := hevery t ht'
  exact ⟨t,by linarith [ht'.1],heq,zero_lt_one.trans hlo,hup.le,hclose⟩

/-- A strictly ordered sequence of recurrent transverse crossings.
All bounds hold at every index, including the exponential clock bound. -/
theorem crossings_quantitative :
    ∀ᵐ x ∂volume, x ∈ luData → x ∈ positiveData ∧
      ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧
        (∀ j, orbit x (T j) 0 = -1) ∧ (∀ j, 0 < field (orbit x (T j)) 0) ∧
        (∀ j : ℕ, (j:ℝ) ≤ Sclock x (T j)) ∧
        Tendsto (fun j => Sclock x (T j)) atTop atTop ∧
        (∃ c : ℝ, 0 < c ∧ ∀ j, c*T j ≤ Real.exp (Sclock x (T j))) ∧
        ∃ q : State, (q = visitCenter ∨ q = Bianchi51.flip visitCenter) ∧
          Tendsto (fun j => orbit x (T j)) atTop (𝓝 q) := by
  filter_upwards [visits_quantitative,clock_lower_ae] with x h hc hx
  obtain ⟨hp,T,hT,_,_,q,hq,ht⟩ := h hx
  obtain ⟨c,hc',hl⟩ := hc hp
  choose t hmin hcross hv hz hdist using fun j : ℕ =>
    crossing_near hT ht hq (max (j:ℝ) (Real.exp j / c))
      (show 0 < 1 / ((j : ℝ) + 1) by positivity)
  have hlo (j : ℕ) : (j:ℝ) ≤ t j := (le_max_left _ _).trans (hmin j)
  have hb (j : ℕ) : c * t j ≤ Real.exp (Sclock x (t j)) :=
    hl _ ((Nat.cast_nonneg j).trans (hlo j)) (hz j)
  have hs (j : ℕ) : (j:ℝ) ≤ Sclock x (t j) :=
    Real.exp_le_exp.mp (((div_le_iff₀' hc').mp ((le_max_right _ _).trans (hmin j))).trans (hb j))
  have htt := tendsto_atTop_mono hlo tendsto_natCast_atTop_atTop
  have hst := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hq' : Tendsto (fun j => orbit x (t j)) atTop (𝓝 q) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hdist j).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨φ,hφ,hmt⟩ := strictMono_subseq_of_tendsto_atTop htt
  exact ⟨hp,t ∘ φ,hmt,htt.comp hφ.tendsto_atTop,fun j => hcross (φ j),fun j => hv (φ j),
    fun j => (Nat.cast_le.mpr (hφ.id_le j)).trans (hs (φ j)),hst.comp hφ.tendsto_atTop,
    ⟨c,hc',fun j => hb (φ j)⟩,q,hq,hq'.comp hφ.tendsto_atTop⟩

end Repeated
