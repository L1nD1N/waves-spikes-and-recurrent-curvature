module
public import Transition.ShearIn

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open Asymptotics

/-! Exact outgoing determinants and the fixed-κ shear.
Here h = exp(-mR). The quantities X and Xdot represent h f and
its time derivative, without differentiating an asymptotic formula. -/

def X (h : ℝ) (f : Jet) := h*f.val
def Xdot (m h : ℝ) (f : Jet) := h*(f.rate-m*f.val)

lemma outU (m χ h : ℝ) (s : Seed) (f : Jet) :
    bracket f (raw true m χ h s).U =
      th h * bracket f s.U + 2*d h *
       (f.val * Xdot m h s.V + 2*m*d h*(h^2*f.val)*(X h s.V+s.U.val) - f.rate * X h s.V) := by
  simp [raw,project,wall,signedT,bracket,sh,X,Xdot,th_add]
  ring

lemma scale_diff {χ : ℝ} (hχ : 0 ≤ χ) (h : ℝ) :
    scale χ h - (scale χ h)⁻¹ = χ*(1+(scale χ h)⁻¹)*h^2 := by
  have hn := scale_ne hχ h
  field_simp
  unfold scale
  ring

/-- The factor on the last correction term is zero for χ=0. For χ=1
the apparent division by h² cancels before taking any limit. -/
lemma outV (m : ℝ) {χ : ℝ} (hχ : 0 ≤ χ) (h : ℝ) (s : Seed) (f : Jet) :
    let k := scale χ h
    bracket f (raw true m χ h s).V =
      k * th h * bracket f s.V +
      2*k⁻¹*d h*(Xdot m h f*s.U.val) -
      2*k*d h*X h f*(s.U.rate+m*X h s.V) +
      χ*(1+k⁻¹)*th h*Xdot m h f*X h s.V := by
  let k := scale χ h
  have he : bracket f (raw true m χ h s).V =
      k * th h * bracket f s.V +
      2*k⁻¹*d h*(Xdot m h f*s.U.val) -
      2*k*d h*X h f*(s.U.rate+m*X h s.V) +
      (k-k⁻¹)*th h*(f.rate-m*f.val)*s.V.val := by
    simp [raw,project,wall,signedT,bracket,sh,X,Xdot,th_add,k]
    ring
  rw [he,show k-k⁻¹ = χ*(1+k⁻¹)*h^2 from scale_diff hχ h]
  simp only [X,Xdot,k]
  ring

def Slow (f : ℝ → ℝ) := bounded (fun t => f t/(1+t))
def Fast (f : ℝ → ℝ) := Tendsto (fun t => (1+t)*f t) atTop (𝓝 0)

variable {m κ χ C : ℝ} {f g : ℝ → ℝ} {a : ℝ}

lemma reciprocal : Tendsto (fun t : ℝ => (1+t)⁻¹) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_left _ _ tendsto_id).inv_tendsto_atTop

lemma Slow.of_limit (hf : Tendsto f atTop (𝓝 a)) : Slow f := by
  simp only [Slow,div_eq_mul_inv]
  exact (hf.mul reciprocal).isBigO_one ℝ

lemma Slow.fast (hf : Slow f) (hg : Fast g) :
    Tendsto (fun t => f t*g t) atTop (𝓝 0) := by
  refine (bounded.mul_zero hf hg).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  field_simp

lemma Fast.zero (hf : Fast f) : Tendsto f atTop (𝓝 0) := by
  simpa only [one_mul] using
    (Slow.of_limit (tendsto_const_nhds (x := (1:ℝ)))).fast hf

lemma decay_fast (hm : 0 < m) : Fast (decay m) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_id.const_mul_atTop hm)
  have he := (decay_zero hm).add (h.div_const m)
  simp only [zero_div, add_zero,Function.comp_def,id,pow_one] at he
  refine he.congr' (.of_forall fun t => ?_)
  unfold decay
  field_simp

lemma Slow.weight (hf : Slow f) (hm : 0 < m) :
    Tendsto (fun t => decay m t * f t) atTop (𝓝 0) := by
  simpa only [mul_comm] using hf.fast (decay_fast hm)

lemma Slow.two (hf : Slow f) (hg : Slow g) (hm : 0 < m) :
    Tendsto (fun t => decay m t^2*f t*g t) atTop (𝓝 0) := by
  have h := (hf.weight hm).mul (hg.weight hm)
  rw [zero_mul] at h
  exact h.congr' (.of_forall fun _ => by ring)

/-- Longitudinal scalar input. The value can grow at most linearly
in R, while the time derivative has a finite limit. -/
structure Long (f : ℝ → Jet) (a : ℝ) : Prop where
  val : Slow (fun t => (f t).val)
  rate : Tendsto (fun t => (f t).rate) atTop (𝓝 a)

/-- Transverse scalar input. Only the leading scaled value and the
vanishing of the scaled derivative times 1+R are needed. -/
structure Trans (m : ℝ) (f : ℝ → Jet) (a : ℝ) : Prop where
  val : Tendsto (fun t => X (decay m t) (f t)) atTop (𝓝 a)
  rate : Fast (fun t => Xdot m (decay m t) (f t))

structure Outgoing (m C : ℝ) (b : ℝ → Frame) : Prop where
  valid : ∀ t, (b t).valid
  J : Long (fun t => (b t).zero.J) 0
  Y : Long (fun t => (b t).zero.Y) wr
  Jm : Trans m (fun t => (b t).trans.J) 0
  Ym : Trans m (fun t => (b t).trans.Y) (-C)

lemma Slow.add (hf : Slow f) (hg : Slow g) : Slow (fun t => f t+g t) := by
  simp only [Slow, add_div]
  exact bounded.add hf hg

variable {p : ℝ → Pair} {s : ℝ → Seed} {F : ℝ → Jet} {x y u v : ℝ}

lemma Long.eval (hj : Long (fun t => (p t).J) x) (hy : Long (fun t => (p t).Y) y)
    (a c : ℝ) : Long (fun t => (p t).eval a c) (a*x+c*y) := by
  constructor
  · have h := (IsBigO.const_mul_left hj.val a).add (IsBigO.const_mul_left hy.val c)
    exact h.congr' (.of_forall fun t => by simp only [Pair.eval]; ring) (.refl _ _)
  · exact (hj.rate.const_mul _).add (hy.rate.const_mul _)

lemma Trans.eval (hj : Trans m (fun t => (p t).J) x) (hy : Trans m (fun t => (p t).Y) y)
    (a c : ℝ) : Trans m (fun t => (p t).eval a c) (a*x+c*y) := by
  constructor
  · refine ((hj.val.const_mul a).add (hy.val.const_mul c)).congr' (.of_forall fun t => ?_)
    simp only [Pair.eval, X]
    ring
  · have h := ((show Tendsto _ _ _ from hj.rate).const_mul a).add
      ((show Tendsto _ _ _ from hy.rate).const_mul c)
    simp only [mul_zero,add_zero] at h
    refine h.congr' (.of_forall fun t => ?_)
    simp only [Pair.eval, Xdot]
    ring

lemma outU_limit (hm : 0 < m) (χ : ℝ) (hf : Long F x)
    (hu : Long (fun t => (s t).U) u) (hv : Trans m (fun t => (s t).V) v)
    (ha : ∀ t, bracket (F t) (s t).U = a) :
    Tendsto (fun t => bracket (F t) (raw true m χ (decay m t) (s t)).U)
      atTop (𝓝 (a+2*(0+0-x*v))) := by
  have h₁ := hf.val.fast hv.rate
  have h₂ := hf.val.two ((Slow.of_limit hv.val).add hu.val) hm
  have hd := d_one hm
  have he := ((th_one hm).mul_const a).add ((hd.const_mul 2).mul
    ((h₁.add ((hd.const_mul (2*m)).mul h₂)).sub (hf.rate.mul hv.val)))
  simp only [outU,ha,mul_assoc]
  simpa only [one_mul,mul_one,mul_zero,mul_assoc] using he

lemma outV_limit (hm : 0 < m) (hχ : 0 ≤ χ) (hf : Trans m F x)
    (hu : Long (fun t => (s t).U) u) (hv : Trans m (fun t => (s t).V) v)
    (ha : ∀ t, bracket (F t) (s t).V = a) :
    Tendsto (fun t => bracket (F t) (raw true m χ (decay m t) (s t)).V)
      atTop (𝓝 (a-2*x*(u+m*v))) := by
  have h₁ : Tendsto (fun t => Xdot m (decay m t) (F t) * (s t).U.val)
      atTop (𝓝 0) := by simpa only [mul_comm] using hu.val.fast hf.rate
  have hk := scale_one χ hm
  have hq := invscale_one χ hm
  have hd := d_one hm
  have ht := th_one hm
  have he := (((hk.mul ht).mul_const a).add (((hq.const_mul 2).mul hd).mul h₁)).sub
    ((((hk.const_mul 2).mul hd).mul hf.val).mul (hu.rate.add (hv.val.const_mul m)))
  have he' := he.add (((((hq.const_add 1).const_mul χ).mul ht).mul hf.rate.zero).mul hv.val)
  simp only [outV _ hχ,ha]
  simpa only [one_mul,mul_one,mul_zero,zero_mul,add_zero] using he'

/-- The outgoing asymptotic comparison in all four unscaled free
coefficients. The scalar C here already includes the factor κ⁻ᵐ. -/
theorem outgoing_limit {b : ℝ → Frame} (hm : 0 < m) (hχ : 0 ≤ χ)
    (hb : Outgoing m C b) (c : Coeff) :
    Tendsto (fun t => endpoint true m χ (decay m t) (b t) c) atTop
      (𝓝 (shear (2*C) (π*m*C^2) c)) := by
  let s := fun t => expand (b t) c
  have hu : Long (fun t => (s t).U) (c 0*0+c 1*wr) :=
    Long.eval (p := fun t => (b t).zero) hb.J hb.Y _ _
  have hv : Trans m (fun t => (s t).V) (c 2*0+c 3*(-C)) :=
    Trans.eval (p := fun t => (b t).trans) hb.Jm hb.Ym _ _
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have h := outU_limit (s := s) hm χ hb.Y hu hv
      (fun t => right _ (hb.valid t).1 (c 0) (c 1))
    have he := h.neg.div_const wr
    convert! he using 2
    simp [shear]
    have := wr_ne
    field_simp
    ring
  · have h := outU_limit (s := s) hm χ hb.J hu hv
      (fun t => left _ (hb.valid t).1 (c 0) (c 1))
    simpa [endpoint,read,s,wr_ne,shear] using h.div_const wr
  · have h := outV_limit (s := s) hm hχ hb.Ym hu hv
      (fun t => right _ (hb.valid t).2 (c 2) (c 3))
    have he := h.neg.div_const wr
    convert! he using 2
    simp [shear,wr]
    have := Real.pi_pos
    field_simp
    ring
  · have h := outV_limit (s := s) hm hχ hb.Jm hu hv
      (fun t => left _ (hb.valid t).2 (c 2) (c 3))
    simpa [endpoint,read,s,wr_ne,shear] using h.div_const wr

end Transition.Shear
