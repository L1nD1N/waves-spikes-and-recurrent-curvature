module
public import Nonlinear.WedgeMotion
public import Nonlinear.WedgeRaw

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Filter
open scoped Topology

/-! The two curvature wedge limits. The group-space argument may move
anywhere above a fixed lower bound. No uniformity on the full line
is asserted. -/

variable {ι : Type*} {l : Filter ι} {t ξ : ι → ℝ} {L ε : ℝ}

structure Limit (x : Bianchi32.Data) (ε h : ℝ) (t ξ : ι → ℝ) (l : Filter ι) (A : ℝ × ℝ) (K : ℝ) : Prop where
  scaled : Tendsto (fun i => scalars (actualJet x ε (t i) (ξ i))) l (𝓝 A)
  quotient : Tendsto (fun i => wedge x ε h (t i) (ξ i) / param x ε (t i) (ξ i)) l
    (𝓝 K)
  regular : ∀ᶠ i in l, (scalars (actualJet x ε (t i) (ξ i))).1 ≠ 0 ∧
    wedge x ε h (t i) (ξ i) ≠ 0

variable (x : Bianchi32.Data) (h : ℝ)

private theorem from_chart {z : Node} {A : ℝ × ℝ} {K : ℝ}
    (hε : ε ≠ 0) (hz : Tendsto (fun i => point x ε (t i) (ξ i)) l (𝓝 z))
    (ha : admissible z) (hf : scalars (curvatureJet z) = A)
    (hne : (scalars (curvatureJet z)).1 ≠ 0) (he : factor z = K) (hk : K ≠ 0) :
    Limit x ε h t ξ l A K := by
  have hu : Tendsto (fun i => scalars (actualJet x ε (t i) (ξ i))) l (𝓝 (scalars (curvatureJet z))) := by
    simp only [actualJet_eq]
    exact (scalars_smooth.continuous.tendsto _).comp ((jet_smooth ha).continuousAt.tendsto.comp hz)
  have he' := hu.fst_nhds.eventually_ne hne
  have hw : Tendsto (fun i => factor (point x ε (t i) (ξ i))) l (𝓝 K) := by
    rw [← he]
    exact (factor_continuous ha hne).tendsto.comp hz
  have hp (i : ι) : param x ε (t i) (ξ i) ≠ 0 := mul_ne_zero hε (seedGroupZ_pos x _ _).ne'
  refine ⟨by rwa [← hf], hw.congr' ?_, ?_⟩
  · filter_upwards [he'] with i hi
    rw [wedge_eq x ε _ _ h hi, mul_div_cancel_left₀ _ (hp i)]
  · filter_upwards [he', hw.eventually_ne hk] with i hi hi'
    exact ⟨hi, by rw [wedge_eq x ε _ _ h hi]; exact mul_ne_zero (hp i) hi'⟩

private theorem from_face {u d n α X W : ℝ} {A B C : ℝ × ℝ} {K : ℝ}
    (hε : ε ≠ 0) (hz : Tendsto (fun i => point x ε (t i) (ξ i)) l (𝓝 (node u d n α 0)))
    (hd : d ≠ 0) (hx : faceX u d = X) (hw : faceW n d = W)
    (hc : clockTime X W d = 6) (he : Evaluation X W d α A B C K) :
    Limit x ε h t ξ l A K := by
  refine from_chart x h hε hz (admissible_node u n α 0 hd) ?_ ?_ ?_ he.nonzero
  · rw [jet_node, rotated_zero, hx, hw, he.background]
  · rw [jet_node, rotated_zero, hx, hw]
    exact he.regular
  · rw [factor_node u n α hd, hx, hw, ← hc]
    exact he.wedge

private theorem param_zero
    (hw : Tendsto (fun i => seedTwist x (t i)) l (𝓝 0))
    (hh : Tendsto (fun i => seedHeight x (t i)) l (𝓝 0))
    (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Tendsto (fun i => param x ε (t i) (ξ i)) l (𝓝 0) := by
  have hm := Complex.continuous_im.continuousAt.tendsto.comp (seedGroupZ_zero x hw hh hξ)
  simpa only [param, Function.comp_def, Complex.zero_im, mul_zero] using hm.const_mul ε

private theorem center_ratio {q : State}
    (ho : Tendsto (fun i => orbit x (t i)) l (𝓝 q)) (hn : q 4 ≠ 0) :
    Tendsto (fun i => Real.sqrt 3/2 * (orbit x (t i) 3 / orbit x (t i) 5)) l
      (𝓝 (Real.sqrt 3/2 * (-q 0 / (2 * q 4)))) := by
  have hu := tendsto_pi_nhds.mp ho
  refine (((hu 0).neg.div ((hu 4).const_mul 2)
    (mul_ne_zero (by norm_num) hn)).const_mul (Real.sqrt 3/2)).congr' ?_
  filter_upwards [(hu 4).eventually_ne hn] with i hi
  have ha := a_pos (orbit_path x) (orbit_pos x) (t i)
  have hj : 2*orbit x (t i) 3*orbit x (t i) 4 + orbit x (t i) 0*orbit x (t i) 5 = 0 :=
    ((orbit_path x).stays (t i)).2
  congr 1
  change -orbit x (t i) 0 / (2 * orbit x (t i) 4) = _
  field_simp
  linear_combination -hj

/-- Uniform in the spatial half-line in the sense of arbitrary moving nets. -/
theorem returns_limit {T : ℕ → ℝ} {q : State} {j : ι → ℕ}
    (hε : ε ≠ 0) (hr : Repeated.Returns x.val T q)
    (hj : Tendsto j l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Limit x ε h (fun i => T (j i)) ξ l
      (-441/256, -2025/64 * (q 4 / (12*Real.sqrt 3/25))) (-172257552/2401) := by
  have hn : q 4 ≠ 0 := by
    rcases hr.center with rfl | rfl <;> simp [Repeated.visitCenter, Bianchi51.flip]
  obtain ⟨hw, hh⟩ := seed_limits x (returns_Sclock x hr)
  have hp := param_zero x (ε := ε) (t := fun i => T (j i)) (hw.comp (hr.late.comp hj))
    (hh.comp (hr.late.comp hj)) hξ
  have ho : Tendsto (fun i => orbit x (T (j i))) l (𝓝 q) := hr.approach.comp hj
  have hz : Tendsto (fun i => point x ε (T (j i)) (ξ i)) l
      (𝓝 (q, Real.sqrt 3/2 * (-q 0 / (2*q 4)), 0)) :=
    ho.prodMk_nhds ((center_ratio x ho hn).prodMk_nhds hp)
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hv : 12*Real.sqrt 3/25 ≠ 0 := by positivity
  rcases hr.center with rfl | rfl
  · have he : (Repeated.visitCenter,
        Real.sqrt 3/2 * (-Repeated.visitCenter 0 / (2*Repeated.visitCenter 4)), (0:ℝ)) =
        node (-1) (48/25) (12*Real.sqrt 3/25) (25/48) 0 := by
      norm_num [Repeated.visitCenter, node]
      field_simp
      norm_num
    rw [he] at hz
    rw [show Repeated.visitCenter 4 = 12 * Real.sqrt 3 / 25 by rfl, div_self hv, mul_one]
    refine from_face x h hε hz (by norm_num) ?_ ?_ ?_ center_positive
    all_goals norm_num [faceX, faceW, clockTime]
    linear_combination hs/2
  · have he : (Bianchi51.flip Repeated.visitCenter,
        Real.sqrt 3/2 * (-(Bianchi51.flip Repeated.visitCenter) 0 /
          (2*(Bianchi51.flip Repeated.visitCenter) 4)), (0:ℝ)) =
        node (-1) (48/25) (-(12*Real.sqrt 3/25)) (-25/48) 0 := by
      norm_num [Repeated.visitCenter, Bianchi51.flip, node]
      field_simp
      norm_num
    rw [he] at hz
    have hg : -2025/64 * ((Bianchi51.flip Repeated.visitCenter) 4 / (12*Real.sqrt 3 / 25)) =
        2025/64 := by
      change -2025/64 * (-(12 * Real.sqrt 3 / 25) / (12*Real.sqrt 3 / 25)) = _
      rw [neg_div (12 * Real.sqrt 3 / 25), div_self hv]
      ring
    rw [hg]
    refine from_face x h hε hz (by norm_num) ?_ ?_ ?_ center_negative
    all_goals norm_num [faceX, faceW, clockTime]
    linear_combination -hs/2

theorem sharp_limit
    (hε : ε ≠ 0) (ho : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp))
    (ht : Tendsto t l atTop) (hξ : ∀ᶠ i in l, L ≤ ξ i) :
    Limit x ε h t ξ l (9312 + 5376 * Real.sqrt 3, 0) (-96) := by
  obtain ⟨hw, hh⟩ := sharp_seed_limits x ho
  have hp := param_zero x (ε := ε) (t := t) (hw.comp ht) (hh.comp ht) hξ
  have ha : Tendsto (fun i => Real.sqrt 3/2 * (orbit x (t i) 3 / orbit x (t i) 5)) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((sharp_ratio x ho).comp ht).const_mul (Real.sqrt 3/2)
  have hz : Tendsto (fun i => point x ε (t i) (ξ i)) l (𝓝 (Trap.sharp, (0:ℝ), (0:ℝ))) :=
    (ho.comp ht).prodMk_nhds (ha.prodMk_nhds hp)
  have he : (Trap.sharp, (0:ℝ), (0:ℝ)) = node 0 kasnerD 0 0 0 := by
    simp [Trap.sharp, node, kasnerD]
  rw [he] at hz
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hd : kasnerD ≠ 0 := by unfold kasnerD; nlinarith
  refine from_face x h hε hz hd ?_ ?_ ?_ kasner
  · rw [faceX, div_eq_iff hd, kasnerD, kasnerX]
    linear_combination -2*hs
  · simp [faceW]
  · unfold clockTime kasnerX kasnerD
    linear_combination (-2 - 2*Real.sqrt 3)*hs

theorem returns_rank {T : ℕ → ℝ} {q : State}
    (hε : ε ≠ 0) (hr : Repeated.Returns x.val T q) (L : ℝ) :
    ∀ᶠ j in atTop, ∀ ξ ≥ L, (scalars (actualJet x ε (T j) ξ)).1 ≠ 0 ∧
      wedge x ε h (T j) ξ ≠ 0 := by
  have hb : ∀ᶠ i in (atTop : Filter ℕ) ×ˢ principal (Set.Ici L), L ≤ i.2 :=
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ hξ => hξ)
  exact eventually_prod_principal_iff.mp
    (returns_limit x h hε hr tendsto_fst hb).regular

theorem sharp_rank (hε : ε ≠ 0)
    (ho : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp)) (L : ℝ) :
    ∀ᶠ t in atTop, ∀ ξ ≥ L, (scalars (actualJet x ε t ξ)).1 ≠ 0 ∧
      wedge x ε h t ξ ≠ 0 := by
  have hb : ∀ᶠ i in (atTop : Filter ℝ) ×ˢ principal (Set.Ici L), L ≤ i.2 :=
    eventually_prod_principal_iff.mpr (Eventually.of_forall fun _ _ hξ => hξ)
  exact eventually_prod_principal_iff.mp
    (sharp_limit x h hε ho tendsto_fst hb).regular

theorem returns_physical_rank {T : ℕ → ℝ} {q : State}
    (hε : ε ≠ 0) (hr : Repeated.Returns x.val T q) (L : ℝ) :
    ∀ᶠ j in atTop, ∀ ξ ≥ L, physicalWedge x ε h (T j) ξ ≠ 0 := by
  filter_upwards [returns_rank x h hε hr L] with j hj ξ hξ
  exact physical_rank x ε h _ _ (hj ξ hξ).1 (hj ξ hξ).2

theorem sharp_physical_rank (hε : ε ≠ 0)
    (ho : Tendsto (orbit x.val) atTop (𝓝 Trap.sharp)) (L : ℝ) :
    ∀ᶠ t in atTop, ∀ ξ ≥ L, physicalWedge x ε h t ξ ≠ 0 := by
  filter_upwards [sharp_rank x h hε ho L] with t ht ξ hξ
  exact physical_rank x ε h _ _ (ht ξ hξ).1 (ht ξ hξ).2

end Nonlinear.Wedge
