module
public import Transition.ShearBase

@[expose] public section
noncomputable section
namespace Transition.Shear
open Filter
open scoped Topology Real

open Asymptotics

/-! Incoming comparison. At z = κ exp L we require only boundedness
of the scalar weighted jets and the two scalar Wronskians.
No phases or twice-differentiated expansions are needed. -/

def decay (m t : ℝ) := Real.exp (-(m*t))
def zin (κ t : ℝ) := κ * Real.exp t
def zout (κ t : ℝ) := κ * Real.exp (-t)

lemma decay_zero {m : ℝ} (hm : 0 < m) : Tendsto (decay m) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hm)

lemma d_one {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => d (decay m t)) atTop (𝓝 1) := by
  simpa [d] using (((decay_zero hm).pow 2).const_add 1).inv₀ (by norm_num)

lemma th_one {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => th (decay m t)) atTop (𝓝 1) := by
  simpa [th] using (((decay_zero hm).pow 2).const_sub 1).mul (d_one hm)

lemma sh_zero {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => sh (decay m t)) atTop (𝓝 0) := by
  simpa [sh] using ((decay_zero hm).const_mul 2).mul (d_one hm)

lemma scale_one (χ : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => scale χ (decay m t)) atTop (𝓝 1) := by
  simpa [scale] using (((decay_zero hm).pow 2).const_mul χ).const_add 1

lemma invscale_one (χ : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun t => (scale χ (decay m t))⁻¹) atTop (𝓝 1) := by
  simpa using (scale_one χ hm).inv₀ one_ne_zero

def bounded (f : ℝ → ℝ) : Prop := f =O[atTop] (fun _ => (1:ℝ))

lemma bounded.mul_zero {f g : ℝ → ℝ} (hf : bounded f) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t => f t*g t) atTop (𝓝 0) :=
  hf.isBoundedUnder_le.smul_tendsto_zero hg

lemma bounded.mul {f g : ℝ → ℝ} (hf : bounded f) (hg : bounded g) :
    bounded (fun t => f t*g t) := by
  unfold bounded at *
  simpa only [one_mul] using hf.mul hg

lemma bounded.add {f g : ℝ → ℝ} (hf : bounded f) (hg : bounded g) :
    bounded (fun t => f t+g t) := Asymptotics.IsBigO.add hf hg

/-- Scalar large-argument inputs, stated in the oscillatory norm. -/
structure Large (κ : ℝ) (f : ℝ → Jet) : Prop where
  val : bounded (fun t => √(zin κ t) * (f t).val)
  rate : bounded (fun t => (f t).rate / √(zin κ t))

structure Incoming (κ : ℝ) (b : ℝ → Frame) : Prop where
  valid : ∀ t, (b t).valid
  J : Large κ (fun t => (b t).zero.J)
  Y : Large κ (fun t => (b t).zero.Y)
  Jm : Large κ (fun t => (b t).trans.J)
  Ym : Large κ (fun t => (b t).trans.Y)

variable {m κ χ : ℝ} {f g : ℝ → Jet} {b : ℝ → Frame}

lemma Large.eval {p : ℝ → Pair} (hf : Large κ (fun t => (p t).J))
    (hg : Large κ (fun t => (p t).Y)) (a c : ℝ) :
    Large κ (fun t => (p t).eval a c) := by
  constructor
  · have h := (IsBigO.const_mul_left hf.val a).add (IsBigO.const_mul_left hg.val c)
    exact h.congr' (.of_forall fun t => by simp only [Pair.eval]; ring) (.refl _ _)
  · have h := (IsBigO.const_mul_left hf.rate a).add (IsBigO.const_mul_left hg.rate c)
    exact h.congr' (.of_forall fun t => by simp only [Pair.eval]; ring) (.refl _ _)

lemma Large.bounded_val (hf : Large κ f) (hk : 0 < κ) :
    bounded (fun t => (f t).val) := by
  have hu : Tendsto (fun t => √(zin κ t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_exp_atTop.const_mul_atTop hk)
  have he := hf.val.mul_zero hu.inv_tendsto_atTop
  have ht : Tendsto (fun t => (f t).val) atTop (𝓝 0) := by
    refine he.congr' (.of_forall fun t => ?_)
    have hx : 0 < zin κ t := mul_pos hk (Real.exp_pos _)
    simp only [Pi.inv_apply]
    field_simp
  exact ht.isBigO_one ℝ

lemma Large.val_rate (hf : Large κ f) (hg : Large κ g) (hk : 0 < κ) :
    bounded (fun t => (f t).val * (g t).rate) := by
  have h := hf.val.mul hg.rate
  unfold bounded at *
  refine h.congr' (.of_forall fun t => ?_) (.refl _ _)
  have hx : 0 < zin κ t := mul_pos hk (Real.exp_pos _)
  field_simp

lemma Large.rate_val (hf : Large κ f) (hg : Large κ g) (hk : 0 < κ) :
    bounded (fun t => (f t).rate * (g t).val) := by
  simpa only [mul_comm] using hg.val_rate hf hk

lemma Large.val_val (hf : Large κ f) (hg : Large κ g) (hk : 0 < κ) :
    bounded (fun t => (f t).val * (g t).val) :=
  (hf.bounded_val hk).mul (hg.bounded_val hk)

lemma Large.bracket (hf : Large κ f) (hg : Large κ g) (hk : 0 < κ) :
    bounded (fun t => bracket (f t) (g t)) :=
  IsBigO.sub (hf.val_rate hg hk) (hf.rate_val hg hk)

/-- Exact incoming determinants, with no asymptotic replacement. -/
lemma inU (m χ h : ℝ) (s : Seed) (f : Jet) :
    bracket f (raw false m χ h s).U =
      th h * bracket f s.U - bracket f s.V * sh h -
      (f.val * s.U.val) * (m * sh h ^ 2) -
      (f.val * s.V.val) * (m * sh h * th h) := by
  simp [raw,project,wall,signedT,bracket]
  ring

lemma inV (m χ h : ℝ) (s : Seed) (f : Jet) :
    let k := scale χ h
    bracket f (raw false m χ h s).V =
      k * th h * bracket f s.V +
      (f.val * s.U.rate) * (k * sh h) -
      (f.rate * s.U.val) * (k⁻¹ * sh h) +
      (f.rate * s.V.val) * ((k - k⁻¹) * th h) +
      (f.val * s.V.val) * (m * (k - k⁻¹ * th h)) -
      (f.val * s.U.val) * (m * k⁻¹ * sh h) := by
  simp [raw,project,wall,signedT,bracket]
  ring

lemma inU_limit {a : ℝ} {s : ℝ → Seed}
    (hm : 0 < m) (hk : 0 < κ) (χ : ℝ) (hf : Large κ f)
    (hu : Large κ (fun t => (s t).U)) (hv : Large κ (fun t => (s t).V))
    (ha : ∀ t, bracket (f t) (s t).U = a) :
    Tendsto (fun t => bracket (f t) (raw false m χ (decay m t) (s t)).U)
      atTop (𝓝 a) := by
  have ht := th_one hm
  have hs := sh_zero hm
  have h₁ := (hf.bracket hv hk).mul_zero hs
  have h₂ := (hf.val_val hu hk).mul_zero
    (show Tendsto (fun t => m * sh (decay m t)^2) atTop (𝓝 0) by
      simpa using (hs.pow 2).const_mul m)
  have h₃ := (hf.val_val hv hk).mul_zero
    (show Tendsto (fun t => m * sh (decay m t) * th (decay m t)) atTop (𝓝 0)
      by simpa using (hs.const_mul m).mul ht)
  simp only [inU,ha]
  simpa only [one_mul,sub_zero] using (((ht.mul_const a).sub h₁).sub h₂).sub h₃

lemma inV_limit {a : ℝ} {s : ℝ → Seed}
    (hm : 0 < m) (hk : 0 < κ) (χ : ℝ) (hf : Large κ f)
    (hu : Large κ (fun t => (s t).U)) (hv : Large κ (fun t => (s t).V))
    (ha : ∀ t, bracket (f t) (s t).V = a) :
    Tendsto (fun t => bracket (f t) (raw false m χ (decay m t) (s t)).V)
      atTop (𝓝 a) := by
  have ht := th_one hm
  have hs := sh_zero hm
  have hc := scale_one χ hm
  have hd := invscale_one χ hm
  have h₁ := (hf.val_rate hu hk).mul_zero
    (show Tendsto (fun t => scale χ (decay m t) * sh (decay m t)) atTop (𝓝 0)
      by simpa using hc.mul hs)
  have h₂ := (hf.rate_val hu hk).mul_zero
    (show Tendsto (fun t => (scale χ (decay m t))⁻¹ * sh (decay m t)) atTop (𝓝 0)
      by simpa using hd.mul hs)
  have h₃ := (hf.rate_val hv hk).mul_zero
    (show Tendsto (fun t => (scale χ (decay m t) - (scale χ (decay m t))⁻¹) *
        th (decay m t)) atTop (𝓝 0) by simpa using (hc.sub hd).mul ht)
  have h₄ := (hf.val_val hv hk).mul_zero
    (show Tendsto (fun t => m * (scale χ (decay m t) - (scale χ (decay m t))⁻¹ *
        th (decay m t))) atTop (𝓝 0) by simpa using (hc.sub (hd.mul ht)).const_mul m)
  have h₅ := (hf.val_val hu hk).mul_zero
    (show Tendsto (fun t => m * (scale χ (decay m t))⁻¹ * sh (decay m t)) atTop (𝓝 0)
      by simpa using (hd.const_mul m).mul hs)
  simp only [inV,ha]
  simpa only [one_mul,sub_zero,add_zero] using
    ((((((hc.mul ht).mul_const a).add h₁).sub h₂).add h₃).add h₄).sub h₅

/-- All four incoming free coefficients converge to the input coefficients
as the left cut is sent to infinity at fixed m and κ. -/
theorem incoming_limit (hm : 0 < m) (hk : 0 < κ) (χ : ℝ) (hb : Incoming κ b)
    (c : Coeff) :
    Tendsto (fun t => endpoint false m χ (decay m t) (b t) c) atTop (𝓝 c) := by
  let s := fun t => expand (b t) c
  have hu : Large κ (fun t => (s t).U) :=
    Large.eval (p := fun t => (b t).zero) hb.J hb.Y _ _
  have hv : Large κ (fun t => (s t).V) :=
    Large.eval (p := fun t => (b t).trans) hb.Jm hb.Ym _ _
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · have h := inU_limit (s := s) hm hk χ hb.Y hu hv
      (fun t => right _ (hb.valid t).1 (c 0) (c 1))
    simpa [endpoint,read,s,wr_ne] using h.neg.div_const wr
  · have h := inU_limit (s := s) hm hk χ hb.J hu hv
      (fun t => left _ (hb.valid t).1 (c 0) (c 1))
    simpa [endpoint,read,s,wr_ne] using h.div_const wr
  · have h := inV_limit (s := s) hm hk χ hb.Ym hu hv
      (fun t => right _ (hb.valid t).2 (c 2) (c 3))
    simpa [endpoint,read,s,wr_ne] using h.neg.div_const wr
  · have h := inV_limit (s := s) hm hk χ hb.Jm hu hv
      (fun t => left _ (hb.valid t).2 (c 2) (c 3))
    simpa [endpoint,read,s,wr_ne] using h.div_const wr

end Transition.Shear
