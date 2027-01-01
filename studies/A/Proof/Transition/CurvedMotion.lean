module
public import Transition.CurvedBase
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Curved
open Tilt Set Filter
open scoped Real Topology

/-! Ordinary derivatives in the tilted homogeneous clock. We determine
the acceleration by differentiating the implicit equation for B. -/

variable {L t : ℝ} {A : ℝ → Base ℝ}

private theorem J_hasDerivAt {v : ℝ → Vec ℝ} {w : Vec ℝ} (hv : HasDerivAt v w t) :
    HasDerivAt (fun s => J (v s)) (J w) t := by
  have hw := hasDerivAt_pi.mp hv
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact hw 2
  · exact hw 3
  · exact hw 0
  · exact hw 1

private theorem F_hasDerivAt
    (hu : HasDerivAt (fun s => (A s).U) (A t).B t)
    (hn : HasDerivAt (fun s => (A s).N) (2 * (A t).N * (A t).M) t) :
    HasDerivAt (fun s => F (A s).U (A s).N)
      (Fu (A t).U (A t).N (A t).B + ((A t).M * (A t).N) • (A t).U) t := by
  have u := hasDerivAt_pi.mp hu
  have n := hn.div_const 2
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · apply (((n.fun_mul (u 0)).fun_add ((u 1).pow 2)).fun_sub ((u 3).pow 2)).congr_deriv
    simp [Fu]
    ring
  · apply ((((n.sub_const 1).fun_sub (u 0)).fun_mul (u 1)).fun_add
      ((u 2).fun_mul (u 3))).congr_deriv
    simp [Fu]
    ring
  · apply ((n.sub_const 1).fun_mul (u 2)).congr_deriv
    simp [Fu]
    ring
  · apply (((n.fun_add (u 0)).fun_mul (u 3)).fun_sub ((u 2).fun_mul (u 1))).congr_deriv
    simp [Fu]
    ring

theorem accel_eq_Bdot (a : Base ℝ) : accel a = a.Bdot := by
  rw [accel, Base.Bdot, mul_comm a.M a.N, mul_comm a.lam a.e]

/-- Differentiating (I + e J) B = F contributes the term
−(λ e) J B before inversion. -/
theorem accel_deriv (ha : Clock.Evolution L A) (ht : t ∈ Clock.source L)
    (he : |(A t).e| < 1) :
    HasDerivAt (fun s => (A s).B) (accel (A t)) t := by
  have he' := ha.de t ht he
  have hf := F_hasDerivAt (ha.dU t ht he) (ha.dN t ht he)
  have hp : 1 - (A t).e ^ 2 ≠ 0 :=
    (sub_pos.mpr (by nlinarith [sq_abs (A t).e, abs_nonneg (A t).e] :
      (A t).e ^ 2 < 1)).ne'
  have hg := (he'.pow 2).const_sub 1
  have hb : DifferentiableAt ℝ (fun s => (A s).B) t :=
    (hg.differentiableAt.inv hp).smul
      (hf.fun_add (he'.neg.smul (J_hasDerivAt hf))).differentiableAt
  have db := hb.hasDerivAt
  let v := deriv (fun s => (A s).B) t
  have hd : HasDerivAt (fun s => F (A s).U (A s).N)
      (mix (A t).e v + ((A t).lam * (A t).e) • J (A t).B) t := by
    refine ((db.fun_add (he'.smul (J_hasDerivAt db))).congr_deriv
      (add_assoc _ _ _).symm).congr_of_eventuallyEq ?_
    filter_upwards [hg.continuousAt.eventually_ne hp] with s hs
    exact ((A s).mix_B hs).symm
  have hm := eq_sub_of_add_eq (hd.unique hf)
  apply db.congr_deriv
  rw [accel, ← hm]
  exact (unmix_mix v (A t).e hp).symm

theorem twist_deriv (ha : Clock.Evolution L A) (ht : t ∈ Clock.source L)
    (he : |(A t).e| < 1) (hn : 0 < (A t).N) :
    HasDerivAt (fun s => twist (A s)) ((A t).M * twist (A t)) t := by
  apply ((ha.dN t ht he).sqrt hn.ne').neg.congr_deriv
  unfold twist
  have hs := (Real.sqrt_pos.mpr hn).ne'
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * (A t).M) (Real.sq_sqrt hn.le)]

theorem state_deriv (ha : Clock.Evolution L A) (h : Interior.RegularWindow L A)
    (ht : t ∈ Clock.source L) :
    HasDerivAt (fun s => state (A s)) (motion (A t)) t := by
  obtain ⟨he,hn,_⟩ := h t (Ioo_subset_Icc_self ht)
  refine (ha.dU t ht he).prodMk ((twist_deriv ha ht he hn).prodMk ?_)
  apply ((ha.de t ht he).neg.smul (accel_deriv ha ht he)).congr_deriv
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem traces_deriv (hd : ContDiff ℝ 1 traces) (ha : Clock.Evolution L A)
    (h : Interior.RegularWindow L A) (ht : t ∈ Clock.source L) :
    HasDerivAt (fun s => traces (state (A s))) (slope (state (A t)) (motion (A t))) t := by
  have d : HasFDerivAt traces (fderiv ℝ traces (state (A t))) (state (A t)) :=
    (hd.differentiable one_ne_zero (state (A t))).hasFDerivAt
  exact d.comp_hasDerivAt t (state_deriv ha h ht)

theorem speed_deriv (hd : ContDiff ℝ 1 traces) (ha : Clock.Evolution L A)
    (h : Interior.RegularWindow L A) (ht : t ∈ Clock.source L) (hr : Regular (A t))
    {logLapse : ℝ → ℝ} (hl : HasDerivAt logLapse (lapseD (A t)) t) :
    HasDerivAt (fun s => Real.log (traces (state (A s))).1 - 4 * logLapse s) (speed (A t)) t := by
  have H : HasDerivAt (fun s => (traces (state (A s))).1)
      (slope (state (A t)) (motion (A t))).1 t := (traces_deriv hd ha h ht).fst
  exact (H.log hr.1.ne').fun_sub (hl.const_mul 4)

theorem rate_deriv (s : Weyl.Degree) (hd : ContDiff ℝ 1 traces) (ha : Clock.Evolution L A)
    (h : Interior.RegularWindow L A) (ht : t ∈ Clock.source L) (hr : Regular (A t)) :
    HasDerivAt (fun u => Weyl.ratio s (traces (state (A u))).1 (traces (state (A u))).2.1
      (traces (state (A u))).2.2) (rate s (state (A t)) (motion (A t))) t := by
  have H := traces_deriv hd ha h ht
  exact Weyl.ratio_deriv s H.fst H.snd.fst H.snd.snd hr.1

/-! Recover the derivatives of the full mode with the spatial representative
fixed at the observation event. Its subsequent lapse evolution is retained. -/

variable {a : Base ℝ} {κ : ℝ} {v : Aug ℂ}

theorem directional_eq_rhs (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) :
    directional a κ v = (a.toComplex.rhs (freq κ) (v.1,v.2.1,0)).1 := by
  simp [directional, Base.rhs, Base.forcing]

theorem spatial_eq_rhs (a : Base ℝ) (κ : ℝ) (v : Aug ℂ) :
    spatial a κ v = (freq κ * a.toComplex.c) • v.1 -
      a.toComplex.e • (a.toComplex.rhs (freq κ) (v.1,v.2.1,0)).1 := by
  rw [spatial, directional_eq_rhs]

theorem varLapse_eq (v : Aug ℂ) (imag : Bool) :
    varLapse v imag = part imag v.2.1 - part imag v.2.2 / 2 := by
  cases imag <;> simp [varLapse, part]

/-- At fixed areal time the lapse is β − (P+s)/2 in logarithmic units. -/
theorem varLapse_deriv {β P : ℝ → ℝ} (s : ℝ) (imag : Bool)
    (hb : HasDerivAt β (part imag v.2.1) t) (hp : HasDerivAt P (part imag v.2.2) t) :
    HasDerivAt (fun u => β u - (P u + s)/2) (varLapse v imag) t := by
  rw [varLapse_eq]
  exact hb.fun_sub ((hp.add_const s).div_const 2)

/-- The same lapse evaluated along the background clock. -/
theorem lapseD_deriv {β P : ℝ → ℝ} (hb : HasDerivAt β (a.M - 1) t)
    (hp : HasDerivAt P (1 + a.U 0) t) (offset : ℝ) :
    HasDerivAt (fun u => β u - (P u + (u + offset))/2) (lapseD a) t := by
  apply (hb.fun_sub ((hp.fun_add ((hasDerivAt_id' t).add_const offset)).div_const 2)).congr_deriv
  unfold lapseD
  ring

/-- At nonzero frequency the admissibility constraints reconstruct the
same lapse and spatial jet from the canonical full lift. -/
theorem full_lift (hk : κ ≠ 0) (hc : a.c ≠ 0)
    (hv : a.toComplex.Admissible (freq κ) v) :
    let b := a.toComplex
    let ω := freq κ
    let m := b.lift ω v.1
    m.2.2 = 0 ∧ b.lin ω m = 0 ∧ b.augment ω m = v ∧
      directional a κ v = (b.rhs ω m).1 ∧
      spatial a κ v = (ω * b.c) • m.1 - b.e • (b.rhs ω m).1 ∧
      ∀ imag, varLapse v imag = part imag m.2.1 - part imag (b.pRead ω m) / 2 := by
  intro b ω m
  have H := Passage.augment_lift hk hc hv
  have hb : m.2.1 = v.2.1 := by
    simpa [Base.augment, Base.b, Base.lift, m, b, ω] using congrArg (fun x : Aug ℂ => x.2.1) H
  have hp : b.pRead ω m = v.2.2 := by
    simpa [Base.pRead, Base.pData, Base.augment, Base.f, m, b, ω, Base.lift] using
      congrArg (fun x : Aug ℂ => x.2.2) H
  have hm : (v.1,v.2.1,(0 : ℂ)) = m := by rw [← hb]; rfl
  refine ⟨rfl, b.lin_lift ω (a.coeff_ne κ hk hc) _, H, ?_, ?_, ?_⟩
  · rw [directional_eq_rhs, hm]
  · rw [spatial_eq_rhs, hm]
    rfl
  · intro imag
    rw [varLapse_eq, hb, hp]

/-! A displacement along homogeneous time shifts both differentials by
the same time multiple. The projected response is invariant. -/

theorem clock_shift (q d w : Jet) (l k τ : ℝ) :
    clock q (d + τ • w) (4 * (l + τ*k)) =
      clock q d (4*l) + τ * clock q w (4*k) := by
  simp only [clock, slope, map_add, map_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  ring

theorem rate_shift (s : Weyl.Degree) (q d w : Jet) (τ : ℝ) :
    rate s q (d + τ • w) = rate s q d + τ * rate s q w := by
  cases s <;> simp only [rate, Weyl.rate, slope, map_add, map_smul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

theorem project_shift (s : Weyl.Degree) (hr : Regular a) (d : Jet) (l τ : ℝ) :
    let q := state a
    let w := motion a
    Weyl.project (speed a) (rate s q w)
        (clock q (d + τ • w) (4 * (l + τ * lapseD a))) (rate s q (d + τ • w)) =
      Weyl.project (speed a) (rate s q w) (clock q d (4*l)) (rate s q d) := by
  intro q w
  rw [clock_shift, rate_shift]
  exact Weyl.project_shift hr.2.ne' _ _ _ _

theorem response_shift (s : Weyl.Degree) (hr : Regular a) (κ : ℝ) (v : Aug ℂ)
    (imag : Bool) (τ : ℝ) :
    let q := state a
    let w := motion a
    let d := perturb a κ v imag + τ • w
    Weyl.project (speed a) (rate s q w)
        (clock q d (4 * (varLapse v imag + τ * lapseD a))) (rate s q d) =
      response s a κ v imag :=
  project_shift s hr (perturb a κ v imag) (varLapse v imag) τ

/-- Along any realizing curve of metric jets and log lapses, the derivative
of the fixed-clock contrast agrees with the prescribed mode response.
The displacement τ along background time is arbitrary. -/
theorem response_deriv (s : Weyl.Degree) (hd : ContDiff ℝ 1 traces) (hr : Regular a)
    (κ : ℝ) (v : Aug ℂ) (imag : Bool) (τ : ℝ)
    {γ : ℝ → Jet} {l : ℝ → ℝ} (hγ : γ t = state a)
    (dg : HasDerivAt γ (perturb a κ v imag + τ • motion a) t)
    (dl : HasDerivAt l (varLapse v imag + τ * lapseD a) t) :
    HasDerivAt (fun r => Weyl.ratio s (traces (γ r)).1 (traces (γ r)).2.1 (traces (γ r)).2.2 -
        rate s (state a) (motion a) / speed a * (Real.log (traces (γ r)).1 - 4 * l r))
      (response s a κ v imag) t := by
  let d := perturb a κ v imag + τ • motion a
  have H : HasDerivAt (fun r => traces (γ r)) (slope (state a) d) t :=
    (hd.differentiable one_ne_zero (state a)).hasFDerivAt.comp_hasDerivAt_of_eq t dg hγ.symm
  have dF : HasDerivAt (fun r => (traces (γ r)).1) (slope (state a) d).1 t := H.fst
  have hp : 0 < (traces (γ t)).1 := hγ.symm ▸ hr.1
  have dh : HasDerivAt (fun r => Real.log (traces (γ r)).1 - 4 * l r)
      (clock (state a) d (4 * (varLapse v imag + τ * lapseD a))) t := by
    have hc := (dF.log hp.ne').fun_sub (dl.const_mul 4)
    rw [hγ] at hc
    exact hc
  have dy : HasDerivAt (fun r => Weyl.ratio s (traces (γ r)).1 (traces (γ r)).2.1
      (traces (γ r)).2.2) (rate s (state a) d) t := by
    have hy := Weyl.ratio_deriv s dF H.snd.fst H.snd.snd hp
    rw [hγ] at hy
    exact hy
  exact (dy.fun_sub (dh.const_mul (rate s (state a) (motion a) / speed a))).congr_deriv
    (response_shift s hr κ v imag τ)

end Transition.Curved
