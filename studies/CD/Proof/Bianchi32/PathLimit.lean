module
public import Bianchi32.PencilLimit

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber Set Transport
open scoped Topology

theorem near_of_same {x y : ℕ → ℝ} {a ε : ℝ} (he : 0 < ε)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 a)) :
    ∀ᶠ n in atTop, |x n-y n| < ε := by
  have H := (hx.sub hy).abs
  rw [sub_self,abs_zero] at H
  exact H.eventually (gt_mem_nhds he)

theorem eventual_tracking {d : ℕ → Data} {T : ℕ → ℝ} {Q C l r δ ε : ℝ}
    {p : ℕ → Icc l r} {p₀ : Icc l r}
    (hl : 0 < l) (hr : r < 1) (hC : 0 < C) (hε : 0 < ε)
    (hp : Tendsto p atTop (𝓝 p₀))
    (hf : AtRay d T (mulW C (Aim.pos Q p₀ δ)) (unitDir (Bianchi32.hp p₀ 0))) :
    ∀ᶠ n in atTop, Aim.tracks (d n) Q (p n) δ (C*T n) ε := by
  have hv : Tendsto (fun n => (p n : ℝ)) atTop (𝓝 (p₀:ℝ)) :=
    (continuous_subtype_val.tendsto _).comp hp
  have H₀ : Tendsto (fun n => Aim.before Q (p n) δ) atTop (𝓝 (Aim.before Q p₀ δ)) :=
    ((pos_cont hl hr).tendsto _).comp hp
  have h₁ : Tendsto (fun n => mm (orbit (d n).val 0) / (C*T n)) atTop
      (𝓝 (Aim.pos Q p₀ δ).m) := by
    have H := (hf.logs .frame1).div_const C
    rw [scaled_coord,mul_div_cancel_left₀ _ hC.ne'] at H
    simpa only [div_div, mul_comm C,coord,walls] using H
  have h₂ : Tendsto (fun n => vv (orbit (d n).val 0) / (C*T n)) atTop
      (𝓝 (Aim.pos Q p₀ δ).v) := by
    have H := (hf.logs .curvature).div_const C
    rw [scaled_coord,mul_div_cancel_left₀ _ hC.ne'] at H
    simpa only [div_div,mul_comm C,coord,walls] using H
  have h₁' : Tendsto (fun n => (Aim.pos Q (p n) δ).m) atTop (𝓝 (Aim.pos Q p₀ δ).m) := by
    exact tendsto_const_nhds.add (H₀.mul (((hv.pow 2).add_const ((0:ℝ)^2)).sub_const 1))
  have h₂' : Tendsto (fun n => (Aim.pos Q (p n) δ).v) atTop (𝓝 (Aim.pos Q p₀ δ).v) := by
    exact tendsto_const_nhds.add (H₀.mul (hv.const_mul (-2)))
  have hc : Tendsto (fun n => height (Bianchi32.hp (p n) 0)) atTop
      (𝓝 (height (Bianchi32.hp p₀ 0))) :=
    (show Continuous (fun x => height (Bianchi32.hp x 0)) by unfold height Bianchi32.hp; fun_prop).tendsto _ |>.comp hv
  have h₃ : Tendsto (fun n => Lane.frame.slope (orbit (d n).val 0)) atTop (𝓝 (Aim.dirM p₀)) := by
    rw [←(unit_slopes _).1]
    exact hf.x.add (hf.z.const_mul _)
  have h₄ : Tendsto (fun n => Lane.curve.slope (orbit (d n).val 0)) atTop (𝓝 (Aim.dirV p₀)) := by
    rw [←(unit_slopes _).2]
    exact (hf.x.const_mul 2).const_add 2
  have h₃' : Tendsto (fun n => Aim.dirM (p n)) atTop (𝓝 (Aim.dirM p₀)) :=
    (((hv.pow 2).add_const ((0:ℝ)^2)).sub_const 1).div hc (height_hp _).ne'
  have h₄' : Tendsto (fun n => Aim.dirV (p n)) atTop (𝓝 (Aim.dirV p₀)) :=
    (hv.const_mul (-2)).div hc (height_hp _).ne'
  exact (near_of_same hε h₁ h₁').and ((near_of_same hε h₂ h₂').and
    ((near_of_same hε h₃ h₃').and (near_of_same hε h₄ h₄')))

theorem uniform_interval {l r : ℝ} {F : ℕ → Icc l r → Prop}
    (h : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → Icc l r) (y : Icc l r),
        Tendsto x atTop (𝓝 y) → ∀ᶠ n in atTop, F (k n) (x n)) :
    ∀ᶠ n in atTop, ∀ x, F n x := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose m hm x hx using hn
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨y,k,hk,hl⟩ := CompactSpace.tendsto_subseq x
  obtain ⟨n,he⟩ := (h (m ∘ k) (hm'.comp hk.tendsto_atTop) (x ∘ k) y hl).exists
  exact hx (k n) he

theorem limit_near {a : ℝ} {f e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hf : ∀ n, |f n-a| < e n) : Tendsto f atTop (𝓝 a) :=
  Free.limit_diff tendsto_const_nhds he (.of_forall fun n => (hf n).le)

theorem shrink {Q : ℝ} {a b : ℝ} (ha : a < Aim.focus Q) (hb : Aim.focus Q < b)
    (hQ : Q < -2) :
    ∃ a' b', a ≤ a' ∧ b' ≤ b ∧ a' < Aim.focus Q ∧ Aim.focus Q < b' ∧ 0 < a' ∧ b' < 1 := by
  have h₀ : 0 < Aim.focus Q := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have h₁ : Aim.focus Q < 1 := (div_lt_iff_of_neg (by linarith : Q < 0)).mpr (by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt ha h₀)
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hb h₁)
  exact ⟨u,v,(max_lt_iff.mp hu).1.le,(lt_min_iff.mp hv').1.le,hu',hv,
    (max_lt_iff.mp hu).2,(lt_min_iff.mp hv').2⟩

theorem small_tolerances :
    ∃ e : ℕ → ℝ, (∀ n, 0 < e n) ∧ Tendsto e atTop (𝓝 0) := by
  exact ⟨fun n => 1 / ((n:ℝ)+1), fun n => by positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

end Bianchi32.Flight
