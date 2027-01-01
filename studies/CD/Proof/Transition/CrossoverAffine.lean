module
public import Transition.Crossover
public import Transition.Longitudinal
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter Set Wall
open scoped Matrix Real Topology

/-! The two zero-order columns have affine asymptotes. The normalization
of the constant mode follows from the Wronskian. -/

variable {f : ℝ → Jet} {a s : ℝ}

lemma slope_bound (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (ha : Long f a) (hs : 0 ≤ s) :
    |(f s).rate - a| ≤ √(Longitudinal.energy f 0) * Real.exp (-s) := by
  let g := fun t => (⟨-(f t).val,-(f t).rate⟩ : Jet)
  have hg (t : ℝ) : JetAt (-(Real.exp (-t))^2) g t := by
    refine ⟨(hf t).1.neg,?_⟩
    convert! (hf t).2.neg using 1
    simp [g]
  obtain ⟨u,hu,hu'⟩ := Longitudinal.rate_limit hf s
  obtain ⟨v,hv,hv'⟩ := Longitudinal.rate_limit hg s
  rw [tendsto_nhds_unique hu' ha.rate,Longitudinal.lower] at hu
  rw [tendsto_nhds_unique hv' ha.rate.neg,Longitudinal.lower] at hv
  have he : Longitudinal.energy g s = Longitudinal.energy f s := by
    simp [Longitudinal.energy,g]
  rw [he] at hv
  have hs' := mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (Longitudinal.decreasing hf hs)) (Real.exp_pos (-s)).le
  apply le_trans _ hs'
  dsimp only [g] at hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma exp_fast {v : ℝ → ℝ} {M : ℝ} (hv : ∀ s, 0 ≤ s → |v s| ≤ M * Real.exp (-s)) :
    Fast v := by
  have he := (show Tendsto _ _ _ from decay_fast (m := 1) zero_lt_one).const_mul M
  simp only [decay,one_mul,mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < 1+t by positivity),mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hv t ht) (by positivity)

theorem affine (hf : ∀ t, JetAt (-(Real.exp (-t))^2) f t) (ha : Long f a) :
    ∃ c : ℝ, Fast (fun t => (f t).val - a*t - c) ∧ Fast (fun t => (f t).rate-a) := by
  let M := √(Longitudinal.energy f 0)
  let v := fun t => (f t).val - a*t
  let lower := fun t => v t - M * Real.exp (-t)
  let upper := fun t => v t + M * Real.exp (-t)
  have hv (t : ℝ) : HasDerivAt v ((f t).rate-a) t := by
    simpa only [mul_one] using! (hf t).1.sub ((hasDerivAt_id' t).const_mul a)
  have he (t : ℝ) := (Longitudinal.exponential t).const_mul M
  have hl : MonotoneOn lower (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun t _ => ((hv t).sub (he t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hv t).sub (he t)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [show deriv lower t = _ from ((hv t).sub (he t)).deriv]
    have h := (abs_le.mp (slope_bound hf ha (show 0 ≤ t from interior_subset ht))).1
    dsimp only [M]
    linarith
  have hu : AntitoneOn upper (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun t _ => ((hv t).add (he t)).continuousAt.continuousWithinAt)
      (fun t _ => ((hv t).add (he t)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [show deriv upper t = _ from ((hv t).add (he t)).deriv]
    have h := (abs_le.mp (slope_bound hf ha (show 0 ≤ t from interior_subset ht))).2
    dsimp only [M]
    linarith
  have hc : ∀ t u, 0 ≤ t → 0 ≤ u → lower t ≤ upper u := by
    intro t u ht hU
    let x := max t u
    have hx : 0 ≤ x := ht.trans (le_max_left _ _)
    refine (hl ht hx (le_max_left _ _)).trans (le_trans ?_ (hu hU hx (le_max_right _ _)))
    have hp : 0 ≤ M * Real.exp (-x) := mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    exact (sub_le_self _ hp).trans (le_add_of_nonneg_right hp)
  let A := lower '' (Ici 0)
  have hB : BddAbove A := ⟨upper 0, by rintro _ ⟨t,ht,rfl⟩; exact hc t 0 ht le_rfl⟩
  refine ⟨sSup A, exp_fast (M := M) ?_,exp_fast (M := M) (fun _ => slope_bound hf ha)⟩
  intro t ht
  have hL : lower t ≤ sSup A := le_csSup hB ⟨t,ht,rfl⟩
  have hU : sSup A ≤ upper t := by
    apply csSup_le (show A.Nonempty from ⟨lower t,t,ht,rfl⟩)
    rintro _ ⟨u,hu,rfl⟩
    exact hc u t hu ht
  dsimp only [lower,upper,v] at hL hU
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma weighted_zero {g : ℝ → ℝ} (hg : Fast g) :
    Tendsto (fun t => t*g t) atTop (𝓝 0) := by
  have he := (show Tendsto _ _ _ from hg).sub hg.zero
  rw [sub_zero] at he
  exact he.congr' (.of_forall fun _ => by ring)

theorem zero_asymptotes {p : ℝ → Pair} (k : ℝ)
    (hj : Long (fun t => (p t).J) 0) (hy : Long (fun t => (p t).Y) wr)
    (dj : ∀ t, JetAt (-(Real.exp (-t))^2) (fun u => (p u).J) t)
    (dy : ∀ t, JetAt (-(Real.exp (-t))^2) (fun u => (p u).Y) t)
    (hp : ∀ t, (p t).valid) :
    ∃ B : ℝ, Tendsto (fun t => (p t).J.val) atTop (𝓝 1) ∧
      Tendsto (fun t => (-t)*(p t).J.rate) atTop (𝓝 0) ∧
      Tendsto (fun t => (shift (k+wr*t) (p t)).Y.val) atTop (𝓝 B) ∧
      Tendsto (fun t => (shift (k+wr*t) (p t)).Y.rate) atTop (𝓝 wr) := by
  obtain ⟨a,ha,hd⟩ := affine dj hj
  obtain ⟨v,hv,_⟩ := affine dy hy
  simp only [zero_mul,sub_zero] at ha hd
  have hjv : Tendsto (fun t => (p t).J.val) atTop (𝓝 a) := by
    simpa using ha.zero.add_const a
  have he : Tendsto (fun _ : ℝ => wr) atTop (𝓝 (a*wr)) := by
    have hu := (hjv.mul hy.rate).sub (hy.val.fast hd)
    rw [sub_zero] at hu
    refine hu.congr' (.of_forall fun t => ?_)
    rw [mul_comm (p t).Y.val]
    exact hp t
  have he' : a = 1 := mul_right_cancel₀ wr_ne (by
    rw [one_mul]; exact tendsto_nhds_unique he tendsto_const_nhds)
  subst a
  have ht := weighted_zero hd
  refine ⟨v-k,hjv,?_,?_,?_⟩
  · simpa only [neg_mul,neg_zero] using ht.neg
  · have hh := ((hv.zero.add_const v).sub (hjv.const_mul k)).sub ((weighted_zero ha).const_mul wr)
    simp only [zero_add,mul_one,mul_zero,sub_zero] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    simp only [shift]
    ring
  · have hh := hy.rate.sub ((hj.rate.const_mul k).add (ht.const_mul wr))
    simp only [mul_zero,add_zero,sub_zero] at hh
    refine hh.congr' (.of_forall fun t => ?_)
    simp only [shift]
    ring

end Transition.Crossover
