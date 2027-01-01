module
public import Transition.CrossoverJump

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! A scalar criterion for convergence at either end. The longitudinal
values may be unbounded. Only their products with the cutoff amplitude
and oriented transverse rates must tend to zero. -/

variable {α : Type*} {l : Filter α} {h : α → ℝ} {p q : α → Pair}
  {f g U W : α → Jet} {a b u v : ℝ}

structure First (l : Filter α) (h : α → ℝ) (f : α → Jet) (u : ℝ) : Prop where
  rate : Tendsto (fun t => (f t).rate) l (𝓝 u)
  val : Tendsto (fun t => h t * (f t).val) l (𝓝 0)

def Mixed (l : Filter α) (f g : α → Jet) :=
  Tendsto (fun t => (f t).val * (g t).rate) l (𝓝 0)

structure Second (l : Filter α) (p : α → Pair) (g : α → Jet) (v : ℝ) : Prop where
  val : Tendsto (fun t => (g t).val) l (𝓝 v)
  J : Mixed l (fun t => (p t).J) g
  Y : Mixed l (fun t => (p t).Y) g

structure EndData (l : Filter α) (h : α → ℝ) (p q : α → Pair) (a b : ℝ) : Prop where
  cut : Tendsto h l (𝓝 0)
  J : First l h (fun t => (p t).J) 0
  Y : First l h (fun t => (p t).Y) wr
  Jm : Second l p (fun t => (q t).J) a
  Ym : Second l p (fun t => (q t).Y) b

lemma Mixed.eval_left (hj : Mixed l (fun t => (p t).J) g)
    (hy : Mixed l (fun t => (p t).Y) g) (x y : ℝ) :
    Mixed l (fun t => (p t).eval x y) g := by
  unfold Mixed at *
  have ht := (hj.const_mul x).add (hy.const_mul y)
  simp only [mul_zero,add_zero] at ht
  exact ht.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring)

lemma Mixed.eval_right (hj : Mixed l f (fun t => (q t).J))
    (hy : Mixed l f (fun t => (q t).Y)) (x y : ℝ) :
    Mixed l f (fun t => (q t).eval x y) := by
  unfold Mixed at *
  have ht := (hj.const_mul x).add (hy.const_mul y)
  simp only [mul_zero,add_zero] at ht
  exact ht.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring)

lemma First.eval (hj : First l h (fun t => (p t).J) a)
    (hy : First l h (fun t => (p t).Y) b) (x y : ℝ) :
    First l h (fun t => (p t).eval x y) (x*a+y*b) := by
  refine ⟨(hj.rate.const_mul x).add (hy.rate.const_mul y),?_⟩
  have ht := (hj.val.const_mul x).add (hy.val.const_mul y)
  simp only [mul_zero,add_zero] at ht
  exact ht.congr' (.of_forall fun _ => by simp only [Pair.eval]; ring)

lemma crossU_limit (out : Bool) (m : ℝ) (hh : Tendsto h l (𝓝 0)) (hf : First l h f a)
    (hu : First l h U u) (hw : Tendsto (fun t => (W t).val) l (𝓝 v))
    (hfw : Mixed l f W) :
    Tendsto (fun t => crossU out m (h t) (U t) (W t) (f t)) l (𝓝 (-(a*v))) := by
  have hd : Tendsto (fun t => d (h t)) l (𝓝 1) := by
    simpa [d] using ((hh.pow 2).const_add 1).inv₀ (by norm_num)
  unfold Mixed at hfw
  have he := (hfw.add ((((hd.const_mul (2*m)).mul hf.val)).mul
    (hu.val.add ((hh.mul hw).const_mul (sign out))))).sub (hf.rate.mul hw)
  simp only [mul_zero,zero_mul,add_zero,zero_sub] at he
  refine he.congr' (.of_forall fun t => ?_)
  unfold crossU offset
  ring

lemma crossV_limit (m : ℝ) (hu : First l h U u)
    (hw : Tendsto (fun t => (W t).val) l (𝓝 v)) (hf : Tendsto (fun t => (f t).val) l (𝓝 a))
    (huf : Mixed l U f) :
    Tendsto (fun t => crossV m (U t) (W t) (f t)) l (𝓝 (a*(u+m*v))) := by
  unfold Mixed at huf
  have he := (hf.mul (hu.rate.add (hw.const_mul m))).sub huf
  rw [sub_zero] at he
  refine he.congr' (.of_forall fun _ => ?_)
  unfold crossV
  ring

def reduced (out : Bool) (m a b : ℝ) (c : Coeff) : Coeff :=
  let v := c 2*a + c 3*b
  let D := sign out * π
  ![c 0+D*(-(wr*v)),c 1,c 2-D*(b*(c 1*wr+m*v)),c 3+D*(a*(c 1*wr+m*v))]

theorem edge_limit (out : Bool) (m : ℝ) (he : EndData l h p q a b) (c : Coeff) :
    Tendsto (fun t => edge out m (h t) (p t) (q t) c) l (𝓝 (reduced out m a b c)) := by
  let U := fun t => (p t).eval (c 0) (c 1)
  let W := fun t => (q t).eval (c 2) (c 3)
  have hu : First l h U (c 1*wr) := by
    simpa only [mul_zero,zero_add] using First.eval (p := p) he.J he.Y (c 0) (c 1)
  have hw : Tendsto (fun t => (W t).val) l (𝓝 (c 2*a+c 3*b)) :=
    (he.Jm.val.const_mul (c 2)).add (he.Ym.val.const_mul (c 3))
  have hd : Tendsto (fun t => d (h t)) l (𝓝 1) := by
    simpa [d] using ((he.cut.pow 2).const_add 1).inv₀ (by norm_num)
  have ht : Tendsto (fun t => th (h t)) l (𝓝 1) := by
    simpa [th] using ((he.cut.pow 2).const_sub 1).mul hd
  have hD := hd.const_mul (sign out * π)
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have hY := crossU_limit out m he.cut he.Y hu hw
      (Mixed.eval_right (q := q) he.Jm.Y he.Ym.Y _ _)
    simpa only [one_mul,mul_one] using! (ht.mul_const (c 0)).add (hD.mul hY)
  · have hJ := crossU_limit out m he.cut he.J hu hw
      (Mixed.eval_right (q := q) he.Jm.J he.Ym.J _ _)
    simpa only [one_mul,mul_one,zero_mul,neg_zero,mul_zero,sub_zero] using!
      (ht.mul_const (c 1)).sub (hD.mul hJ)
  · have hY := crossV_limit m hu hw he.Ym.val
      (Mixed.eval_left (p := p) he.Ym.J he.Ym.Y _ _)
    simpa only [one_mul,mul_one] using! (ht.mul_const (c 2)).sub (hD.mul hY)
  · have hJ := crossV_limit m hu hw he.Jm.val
      (Mixed.eval_left (p := p) he.Jm.J he.Jm.Y _ _)
    simpa only [one_mul,mul_one] using! (ht.mul_const (c 3)).add (hD.mul hJ)

lemma reduced_in (m a : ℝ) :
    reduced false m a 0 = jump a 0 (π*m*a^2) := by
  have hp := Real.pi_pos
  ext c i
  fin_cases i <;> simp [reduced,jump,sign,wr] <;> field_simp <;> ring

lemma reduced_out (m C : ℝ) :
    reduced true m 0 (-C) = outgoing m C := by
  have hp := Real.pi_pos
  ext c i
  fin_cases i <;> simp [reduced,outgoing,shear,sign,wr] <;> field_simp <;> ring

theorem edge_matrix_limit (out : Bool) (m : ℝ) (he : EndData l h p q a b) :
    Tendsto (fun t => columns (edge out m (h t) (p t) (q t))) l
      (𝓝 (columns (reduced out m a b))) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (edge_limit out m he (basis j)) i

end Transition.Crossover
