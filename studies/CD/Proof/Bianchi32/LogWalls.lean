module
public import BianchiAttractor.Conjecture
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor

/-! All derivatives are taken along the actual constrained flow. The expressions
below do not divide by either b or n. The velocity Z is scaled here by √3. -/
def Bsq (q : State) := q 3 ^ 2 + q 5 ^ 2
def amp (q : State) := Real.sqrt (Bsq q)
def hh (q : State) := q 3 / amp q
def ee (q : State) := q 5 ^ 2 / Bsq q
def ss (q : State) := q 4 * amp q / q 5
def zz (q : State) := q 1 + q 0/2
def yy (q : State) := Real.arsinh (q 3 / q 5)
def mm (q : State) := -Real.log (q 2)
def ll (q : State) := -Real.log (q 5)
def uu (q : State) := -Real.log (Bsq q)/2
def vv (q : State) := ll q - uu q
def dm (q : State) := q 0 + 2*q 1 - 2*radial q
def dl (q : State) := 2-q 1-2*radial q
def du (q : State) := -2*q 0-q 1-2*radial q+2*ee q
def dv (q : State) := 2+2*q 0-2*ee q

variable {q : State} {f : ℝ → State} {t : ℝ}

lemma Bsq_pos (ha : 0 < q 5) : 0 < Bsq q := by unfold Bsq; positivity
lemma amp_pos (ha : 0 < q 5) : 0 < amp q := Real.sqrt_pos.mpr (Bsq_pos ha)
lemma amp_sq (q : State) : amp q ^ 2 = Bsq q := Real.sq_sqrt (by unfold Bsq; positivity)

lemma hsq (ha : 0 < q 5) : hh q ^ 2 + ee q = 1 := by
  rw [hh,div_pow,amp_sq,ee,←add_div]
  exact div_self (Bsq_pos ha).ne'

lemma mixed (hs : q ∈ space) (ha : 0 < q 5) : 2*ss q*hh q = -q 0 := by
  have hc := hs.2
  unfold codazzi at hc
  have hb := amp_pos ha
  unfold ss hh
  field_simp
  linarith

lemma s_norm (ha : 0 < q 5) : ss q^2 * ee q = q 4^2 := by
  have hb := Bsq_pos ha
  rw [ss,div_pow,mul_pow,amp_sq,ee]
  field_simp

lemma rho_eq (ha : 0 < q 5) : radial q = (ss q ^ 2 + Bsq q) * ee q := by
  rw [add_mul,s_norm ha,radial,ee]
  have hb := Bsq_pos ha
  field_simp

lemma sphere (hs : q ∈ space) (ha : 0 < q 5) :
    zz q^2/3 + ss q^2 + Bsq q + q 2^2 = 1 := by
  have h1 := congrArg (fun x : ℝ => x^2) (mixed hs ha)
  have h2 := hsq ha
  have h3 := s_norm ha
  have hg := hs.1
  unfold gauss at hg
  unfold zz Bsq
  linear_combination hg/3 + h1/4 - ss q^2 * h2 + h3

lemma dBsq_id (hs : q ∈ space) (ha : 0 < q 5) :
    2*q 3*field q 3+2*q 5*field q 5 = -2 * du q * Bsq q := by
  have hc := hs.2
  unfold codazzi at hc
  have he : ee q * Bsq q = q 5^2 := div_mul_cancel₀ _ (Bsq_pos ha).ne'
  simp only [du,field,Matrix.cons_val_three] 
  simp [Bsq] at he ⊢
  linear_combination -4*q 5*hc + 4*he

variable (h : Path f)
include h

lemma derivBsq (ha : 0 < f t 5) :
    HasDerivAt (fun s => Bsq (f s)) (-2*du (f t)*Bsq (f t)) t := by
  rw [←dBsq_id (h.stays t) ha]
  convert! ((h.at_i t 3).pow 2).add ((h.at_i t 5).pow 2) using 1
  simp

lemma derivM (hr : 0 < f t 2) :
    HasDerivAt (fun s => mm (f s)) (dm (f t)) t := by
  convert! ((h.at_i t 2).log hr.ne').neg using 1
  simp [dm,field]
  field_simp
  ring

lemma derivL (ha : 0 < f t 5) :
    HasDerivAt (fun s => ll (f s)) (dl (f t)) t := by
  convert! ((h.at_i t 5).log ha.ne').neg using 1
  simp [dl,field]
  field_simp
  ring

lemma derivU (ha : 0 < f t 5) :
    HasDerivAt (fun s => uu (f s)) (du (f t)) t := by
  have hb := Bsq_pos ha
  convert! (((derivBsq h ha).log hb.ne').neg.div_const 2) using 1
  field_simp

lemma derivV (ha : 0 < f t 5) :
    HasDerivAt (fun s => vv (f s)) (dv (f t)) t := by
  convert! (derivL h ha).sub (derivU h ha) using 1
  unfold dv dl du
  ring

lemma derivZ :
    HasDerivAt (fun s => zz (f s)) (2*radial (f t)*zz (f t)+6*f t 2^2-3*Bsq (f t)) t := by
  convert! (h.at_i t 1).add ((h.at_i t 0).div_const 2) using 1
  simp [zz,field,Bsq]
  ring

lemma derivAmp (ha : 0 < f t 5) :
    HasDerivAt (fun s => amp (f s)) (-du (f t)*amp (f t)) t := by
  have hb := amp_pos ha
  convert! (derivBsq h ha).sqrt (Bsq_pos ha).ne' using 1
  change _ = _ / (2 * amp (f t))
  rw [eq_div_iff (by positivity)]
  linear_combination -2 * du (f t) * (amp_sq (f t))

lemma derivS (ha : 0 < f t 5) :
    HasDerivAt (fun s => ss (f s))
      (2*(radial (f t)-ee (f t))*ss (f t)+3*Bsq (f t)*hh (f t)) t := by
  convert! (((h.at_i t 4).mul (derivAmp h ha)).div (h.at_i t 5) ha.ne') using 1
  have hb := amp_pos ha
  simp [ss,hh,field,du]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => 3*f t 3*f t 5*z) (amp_sq (f t))]

lemma derivY (ha : 0 < f t 5) :
    HasDerivAt (fun s => yy (f s)) (2*hh (f t)-4*ss (f t)) t := by
  have hb := amp_pos ha
  have e : Real.sqrt (1 + (f t 3/f t 5)^2) = amp (f t) / f t 5 := by
    rw [←Real.sqrt_sq (show 0 ≤ amp (f t) / f t 5 from by positivity)]
    congr 1
    rw [div_pow,div_pow,amp_sq,Bsq]
    field_simp
    ring
  convert! (((h.at_i t 3).div (h.at_i t 5) ha.ne').arsinh) using 1
  simp only [Pi.div_apply,e,smul_eq_mul]
  simp [hh,ss,field]
  field_simp
  have hc := (h.stays t).2
  unfold codazzi at hc
  have hb2 := amp_sq (f t)
  unfold Bsq at hb2
  linear_combination -2*f t 3*hc - 4*f t 4*hb2

end Bianchi32

