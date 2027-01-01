module
public import Nonlinear.Main
public import Nonlinear.Wedge

@[expose] public section
noncomputable section

namespace Nonlinear

open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter MeasureTheory Gate
open scoped Topology

/-! Unscaled quadratic curvature on the exact nonlinear family.
The additive constant h in the lapse clock is arbitrary but fixed. -/

variable (x : Bianchi32.Data)

theorem actualJet_transformedJet (ε t ξ : ℝ) :
    Wedge.actualJet x ε t ξ = transformedJet x ε t ξ := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp only [Wedge.actualJet, Wedge.profile, Ehlers.transfer_N, seedGroupPoint, seedProfile_point,
      seedFields_N, transformedJet]
  · exact (transformedJet_space x ε t ξ).deriv

theorem physical_eq (ε h t ξ : ℝ) :
    Wedge.physical x ε h t ξ = Real.exp (2 * Wedge.chi x ε h t ξ) • invariants x ε t ξ := by
  rw [Wedge.physical, actualJet_transformedJet]
  rfl

theorem hubble_clock_lower {t : ℝ} (ht : 0 ≤ t) :
    2*t ≤ 6*t - 2*Sclock x.val t := by
  have hh : 2*0 - Sclock x.val 0 ≤ 2*t - Sclock x.val t := by
    refine Growth.mono_of_rate (g := fun a => 2*a - Sclock x.val a) ht fun a _ =>
      ⟨_, ((hasDerivAt_id' a).const_mul 2).sub (derivSclock x.val a), ?_⟩
    have hg := ((orbit_path x.val).stays a).1
    unfold gauss at hg
    unfold radial
    nlinarith [sq_nonneg (orbit x.val a 0 + orbit x.val a 1),
      sq_nonneg (orbit x.val a 0), sq_nonneg (orbit x.val a 1),
      sq_nonneg (orbit x.val a 2), sq_nonneg (orbit x.val a 3)]
  rw [Sclock_zero] at hh
  linarith

variable {α : Type*} {l : Filter α} {t ξ : α → ℝ} {L : ℝ} (ε h : ℝ)

theorem physical_scale {q : State}
    (ht : Tendsto t l atTop) (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 q))
    (hd : 0 < 2 - q 1) (ha : q 5 = 0)
    (hw : Tendsto (seedTwist x) atTop (𝓝 0)) (hh : Tendsto (seedHeight x) atTop (𝓝 0))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => Real.exp (2 * Wedge.chi x ε h (t i) (ξ i))) l atTop := by
  have hc : Tendsto (fun i => 6*t i - 2*Sclock x.val (t i)) l atTop := by
    refine tendsto_atTop_mono' l ?_ (ht.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    exact (ht.eventually (eventually_ge_atTop (0:ℝ))).mono fun _ hi => hubble_clock_lower x hi
  have ho' := tendsto_pi_nhds.mp ho
  have hΔ : (2-q 1)^2 - (q 5)^2 ≠ 0 := by
    simpa [ha] using pow_ne_zero 2 hd.ne'
  have hu := ((((ho' 1).const_sub 2).pow 2).sub ((ho' 5).pow 2)).log hΔ
  have hz : Tendsto (fun i => Ehlers.den ε (seedGroupZ x (t i) (ξ i))) l (𝓝 1) := by
    simpa only [Ehlers.den, mul_zero, add_zero] using
      (((seedGroupZ_zero x (t := t) (hw.comp ht) (hh.comp ht) hξ).const_mul
        (ε : ℂ)).const_add 1)
  have he := (hz.norm.log (by simp)).const_mul 2
  apply Real.tendsto_exp_atTop.comp
  apply Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  simp only [Wedge.chi, sub_eq_add_neg]
  exact (tendsto_const_nhds.add_atTop (hc.atTop_add hu)).atTop_add he.neg

private theorem sharp_d_positive : 0 < 2 - Trap.sharp 1 := by
  change 0 < 2 - Real.sqrt 3
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem physical_returns {T : ℕ → ℝ} {q : State} {j : α → ℕ}
    (hr : Repeated.Returns x.val T q)
    (hj : Tendsto j l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => (Wedge.physical x ε h (T (j i)) (ξ i)).1) l atBot := by
  obtain ⟨hw, hh⟩ := seed_limits x (returns_Sclock x hr)
  have hq : 0 < 2 - q 1 ∧ q 5 = 0 ∧ q 2 = 0 := by
    rcases hr.center with rfl | rfl <;> norm_num [Repeated.visitCenter, Bianchi51.flip]
  have ht := hr.late.comp hj
  have ho := hr.approach.comp hj
  have hscale := physical_scale x ε h (t := T ∘ j) ht ho hq.1 hq.2.1 hw hh hξ
  have hjet := transformedJet_returns x ε hr ht ho hq.1 hq.2.1 hq.2.2 hξ
  have hF := ((Wedge.scalars_smooth.continuous.tendsto _).comp hjet).fst_nhds
  rw [invariant_return hr.center] at hF
  simp only [physical_eq, Prod.smul_fst, smul_eq_mul]
  exact hscale.atTop_mul_neg (by norm_num : -(441:ℝ)/256 < 0) hF

theorem physical_kasner {T : ℕ → ℝ} {q : State}
    (hr : Repeated.Returns x.val T q) (ht : Tendsto t l atTop)
    (ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 Trap.sharp))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => (Wedge.physical x ε h (t i) (ξ i)).1) l atTop := by
  obtain ⟨hw, hh⟩ := seed_limits x (returns_Sclock x hr)
  have hscale := physical_scale x ε h ht ho sharp_d_positive rfl hw hh hξ
  have hjet := transformedJet_returns x ε hr ht ho sharp_d_positive rfl rfl hξ
  have hF := (Wedge.scalars_smooth.continuous.tendsto _).comp hjet
  rw [invariant_kasner] at hF
  simp only [physical_eq, Prod.smul_fst, smul_eq_mul]
  exact hscale.atTop_mul_pos positiveValue_pos hF.fst_nhds

theorem physical_captured (hx : Quiet x.val)
    (ht : Tendsto t l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => (Wedge.physical x ε h (t i) (ξ i)).1) l atTop := by
  obtain ⟨hw, hh⟩ := sharp_seed_limits x hx
  have ho : Tendsto (fun i => orbit x.val (t i)) l (𝓝 Trap.sharp) :=
    (show Tendsto (orbit x.val) atTop (𝓝 Trap.sharp) from hx).comp ht
  have hscale := physical_scale x ε h ht ho sharp_d_positive rfl hw hh hξ
  have hjet := transformedJet_sharp x ε hx ht hξ
  have hF := (Wedge.scalars_smooth.continuous.tendsto _).comp hjet
  rw [invariant_kasner] at hF
  simp only [physical_eq, Prod.smul_fst, smul_eq_mul]
  exact hscale.atTop_mul_pos positiveValue_pos hF.fst_nhds

/-- The order of quantifiers is uniform in ξ, with the time threshold
allowed to depend on the bound, the scale, the parameter and the half-line. -/
def PhysicalRecurs (x : Bianchi32.Data) : Prop :=
  ∃ (T S : ℕ → ℝ) (q : State), Repeated.Returns x.val T q ∧
    Tendsto S atTop atTop ∧ Tendsto (fun j => orbit x.val (S j)) atTop (𝓝 Trap.sharp) ∧
    ∀ ε h L K : ℝ, ∀ᶠ j in atTop, ∀ ξ ≥ L,
      (Wedge.physical x ε h (T j) ξ).1 < -K ∧ K < (Wedge.physical x ε h (S j) ξ).1 ∧
      (ε ≠ 0 → Wedge.physicalWedge x ε h (T j) ξ ≠ 0)

/-- The captured orbit has an entire tail, with no passage to a subsequence. -/
def PhysicalTail (x : Bianchi32.Data) : Prop :=
  ∀ ε h L K : ℝ, ∀ᶠ t in atTop, ∀ ξ ≥ L,
    K < (Wedge.physical x ε h t ξ).1 ∧ (ε ≠ 0 → Wedge.physicalWedge x ε h t ξ ≠ 0)

theorem physical_recurs (hx : Typical x.val) : PhysicalRecurs x := by
  obtain ⟨T, q, hr⟩ := hx.crossing
  obtain ⟨S, ht, ho⟩ := hx.kasner
  refine ⟨T, S, q, hr, ht, ho, ?_⟩
  intro ε h L K
  have hb : ∀ᶠ i in (atTop : Filter ℕ) ×ˢ principal (Set.Ici L), L ≤ i.2 :=
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ hξ => hξ)
  have hn := physical_returns x ε h hr tendsto_fst hb
  have hp := physical_kasner x ε h hr (t := S ∘ Prod.fst) (ht.comp tendsto_fst) (ho.comp tendsto_fst) hb
  have hw : ∀ᶠ j in atTop, ∀ ξ ≥ L, ε ≠ 0 → Wedge.physicalWedge x ε h (T j) ξ ≠ 0 := by
    by_cases hε : ε = 0
    · exact Eventually.of_forall fun _ _ _ he => (he hε).elim
    · filter_upwards [Wedge.returns_physical_rank x h hε hr L] with j hj ξ hξ _
      exact hj ξ hξ
  filter_upwards [eventually_prod_principal_iff.mp (hn.eventually (eventually_lt_atBot (-K))),
    eventually_prod_principal_iff.mp (hp.eventually (eventually_gt_atTop K)), hw] with j hn' hp' hw' ξ hξ
  exact ⟨hn' ξ hξ, hp' ξ hξ, hw' ξ hξ⟩

theorem physical_tail (hx : Quiet x.val) : PhysicalTail x := by
  intro ε h L K
  have hb : ∀ᶠ i in (atTop : Filter ℝ) ×ˢ principal (Set.Ici L), L ≤ i.2 :=
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ hξ => hξ)
  have hp := physical_captured x ε h hx tendsto_fst hb
  have hw : ∀ᶠ t in atTop, ∀ ξ ≥ L, ε ≠ 0 → Wedge.physicalWedge x ε h t ξ ≠ 0 := by
    by_cases hε : ε = 0
    · exact Eventually.of_forall fun _ _ _ he => (he hε).elim
    · filter_upwards [Wedge.sharp_physical_rank x h hε hx L] with t ht ξ hξ _
      exact ht ξ hξ
  filter_upwards [eventually_prod_principal_iff.mp (hp.eventually (eventually_gt_atTop K)), hw]
    with t hp' hw' ξ hξ
  exact ⟨hp' ξ hξ, hw' ξ hξ⟩

/-- Both signs become unbounded on the recurrent solution. A sequence of
exact solutions converging smoothly on compact parts of the initial line
has a uniformly positive divergent tail on each right half-line. -/
theorem physical_alternative :
    ∀ᵐ z ∂volume, z ∈ luData → ∃ x : Bianchi32.Data, x.val = z ∧
      (∀ ε : ℝ, Exact x ε) ∧ PhysicalRecurs x ∧
      ∃ y : ℕ → Bianchi32.Data, Tendsto y atTop (𝓝 x) ∧
        (∀ n, y n ≠ x ∧ Quiet (y n).val ∧ PhysicalTail (y n)) ∧
        ∀ ε : ℝ, ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 ε) →
          SmoothApproach y e x ε ∧ ∀ n, Exact (y n) (e n) := by
  filter_upwards [typical] with z hz h
  let x : Bianchi32.Data := ⟨z, (hz h).positive⟩
  obtain ⟨he, _, _, y, hy, hq, ha⟩ := discontinuity (x := x) (hz h)
  refine ⟨x, rfl, he, physical_recurs x (hz h), y, hy, fun n => ?_, ha⟩
  exact ⟨(hq n).1, (hq n).2.1, physical_tail _ (hq n).2.1⟩

end Nonlinear
