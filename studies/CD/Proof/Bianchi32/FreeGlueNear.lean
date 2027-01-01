module
public import Bianchi32.FreeJet

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiAttractor Filter Set Flight Transport
open scoped Topology Real

/-! A bound on the derivative on a closed interval gives strict bounds
on values there. Continuity extends these inequalities to neighborhoods
of the endpoints. Only clearance needs to be imposed on a neighborhood. -/

variable {f : ℝ → Data} {x D R l r : ℝ} {d : Data}

theorem arc_displacement {u : ℝ → ℝ} (hz : 0 ∈ Icc l r)
    (hu : ∀ y ∈ Icc l r, DifferentiableAt ℝ u y) (hd : ∀ y ∈ Icc l r, |deriv u y| ≤ D)
    (hx : x ∈ Icc l r) :
    |u x - u 0| ≤ D*|x| := by
  have hc : ContinuousOn u (Icc l r) := fun y hy => (hu y hy).continuousAt.continuousWithinAt
  have hh (a b : ℝ) (ha : l ≤ a) (hb : b ≤ r) (hab : a < b) :
      |u b - u a| ≤ D*|b-a| := by
    obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope u (deriv u) hab (hc.mono
      (Icc_subset_Icc ha hb)) (fun y hy => (hu y ⟨ha.trans hy.1.le,hy.2.le.trans hb⟩).hasDerivAt)
    have h := hd y ⟨ha.trans hy.1.le,hy.2.le.trans hb⟩
    rwa [he,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr hab).ne')] at h
  rcases lt_trichotomy x 0 with h|h|h
  · rw [abs_sub_comm]
    simpa using hh x 0 hx.1 hz.2 h
  · subst x; simp
  · simpa using hh 0 x hz.1 hx.2 h

theorem radius_slack (p : Plan) : 1/p.x^22 < p.scale.radius := by
  refine lt_of_lt_of_le ?_ p.radius
  exact one_div_lt_one_div_of_lt (pow_pos p.x0 _) (pow_lt_pow_right₀
    (by linarith only [p.large] : 1 < p.x) (by decide))

theorem near_of_bounds (p : Plan) (hf : Smooth f x)
    (hu : ∀ᶠ z in 𝓝 x, Free.Above p.w (jet f z).Y)
    (hp : ∀ i, |Free.position f 0 i x - Free.position (fun _ : ℝ => d) 0 i 0| <
      p.scale.H*p.scale.radius)
    (hv : ∀ i, |Free.velocity f 0 i x - Free.velocity (fun _ : ℝ => d) 0 i 0| <
      p.scale.radius) :
    ∀ᶠ z in 𝓝 x, Free.Near p.scale (f z) d := by
  have ha (i : Wall) : ∀ᶠ z in 𝓝 x,
      |Free.position f 0 i z - Free.position (fun _ : ℝ => d) 0 i 0| ≤
        p.scale.H*p.scale.radius :=
    (((Free.position_smooth hf (τ := 0) contDiffAt_const i).continuousAt.sub
      continuousAt_const).abs) (ge_mem_nhds (hp i))
  have hb (i : Wall) : ∀ᶠ z in 𝓝 x,
      |Free.velocity f 0 i z - Free.velocity (fun _ : ℝ => d) 0 i 0| ≤ p.scale.radius :=
    (((Free.velocity_smooth hf (τ := 0) contDiffAt_const i).continuousAt.sub
      continuousAt_const).abs) (ge_mem_nhds (hv i))
  filter_upwards [hu,ha .frame1,ha .frame3,ha .curvature,hb .frame1,hb .frame3,hb .curvature]
    with y hy h1 h2 h3 h4 h5 h6
  refine ⟨hy,?_,?_⟩
  · intro i
    cases i
    · exact h1
    · exact h2
    · exact h3
  · intro i
    cases i
    · exact h4
    · exact h5
    · exact h6

theorem near_on_interval (p : Plan) (hz : 0 ∈ Icc l r) (h0 : f 0 = d)
    (hf : ∀ y ∈ Icc l r, Smooth f y)
    (hu : ∀ y ∈ Icc l r, ∀ᶠ z in 𝓝 y, Free.Above p.w (jet f z).Y)
    (hp : ∀ y ∈ Icc l r, limW (jet f y).U (D*p.T))
    (hv : ∀ y ∈ Icc l r, ∀ i, |deriv (Free.velocity f 0 i) y| ≤ D)
    (hD : D*R ≤ 1/p.x^22) (hx : x ∈ Icc l r) (hr : |x| ≤ R) :
    ∀ᶠ z in 𝓝 x, Free.Near p.scale (f z) d := by
  subst d
  have hd : 0 ≤ D := (abs_nonneg _).trans (hv 0 hz .frame1)
  have he := ((mul_le_mul_of_nonneg_left hr hd).trans hD).trans_lt (radius_slack p)
  refine near_of_bounds p (hf x hx) (hu x hx) (fun i => ?_) (fun i => ?_)
  · have hh := arc_displacement hz
      (fun y hy => (Free.position_smooth (hf y hy) (τ := 0) contDiffAt_const i).differentiableAt
        one_ne_zero) (D := D*p.T) (fun y hy => by rw [←jet_pos]; exact hp y hy i) hx
    refine hh.trans_lt ?_
    change _ < 2*p.T*p.scale.radius
    linarith only [mul_lt_mul_of_pos_left he p.T0,mul_pos p.T0 p.scale.radius_pos]
  · have hh := arc_displacement hz
      (fun y hy => (Free.velocity_smooth (hf y hy) (τ := 0) contDiffAt_const i).differentiableAt
        one_ne_zero) (fun y hy => hv y hy i) hx
    exact hh.trans_lt he

theorem near_of_deriv (p : Plan) (h0 : f 0 = d)
    (hf : ∀ y ∈ Icc (-r) r, Smooth f y)
    (hu : ∀ y ∈ Icc (-r) r, ∀ᶠ z in 𝓝 y, Free.Above p.w (jet f z).Y)
    (hp : ∀ y ∈ Icc (-r) r, limW (jet f y).U (D*p.T))
    (hv : ∀ y ∈ Icc (-r) r, ∀ i, |deriv (Free.velocity f 0 i) y| ≤ D)
    (hD : D*r ≤ 1/p.x^22) :
    ∀ y ∈ Icc (-r) r, ∀ᶠ z in 𝓝 y, Free.Near p.scale (f z) d := by
  intro y hy
  exact near_on_interval p ⟨by linarith [hy.1,hy.2],by linarith [hy.1,hy.2]⟩ h0
    hf hu hp hv hD hy (abs_le.mpr hy)

end Bianchi32.Quant
