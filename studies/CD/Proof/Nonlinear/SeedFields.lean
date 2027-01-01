module

public import Nonlinear.SeedClock

/-! Areal fields from the actual real orbit, with the twists fixed by the
group chart. The derivatives in this file are in Hubble time at fixed ξ. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Transition.Tilt Ehlers

variable (x : Bianchi32.Data)

def seedBase (t : ℝ) : Base ℝ := Repeated.tilt (seedVI x t)

theorem seedBase_c_pos (t : ℝ) : 0 < (seedBase x t).c :=
  div_pos (seedInterior x t).a (seedInterior x t).d

theorem seedBase_N_pos (t : ℝ) : 0 < (seedBase x t).N :=
  div_pos (mul_pos (by norm_num) (pow_pos (seedInterior x t).r 2)) (seedInterior x t).delta

@[simp] theorem seedBase_e (t : ℝ) : (seedBase x t).e = (seedBase x t).c :=
  one_mul _

theorem seedBase_flux (t : ℝ) :
    dot (seedBase x t).U (J (seedBase x t).U)/4 = (seedBase x t).c * (seedBase x t).M := by
  rw [← seedBase_e]
  apply sub_eq_zero.mp
  change (seedBase x t).constraint = 0
  have h := seedInterior x t
  rw [seedBase, ← h.tilt_eq]
  exact ((seedVI x t).on_shell (c := (seedVI x t).a / (seedVI x t).d)
    h.c h.G h.J h.r.ne').1

theorem seedBase_wave (t : ℝ) :
    (seedBase x t).B = J ((-(seedBase x t).c) • (seedBase x t).B) +
      F (seedBase x t).U (seedBase x t).N := by
  rw [← (seedBase x t).mix_B (seedInterior x t).e, Transition.Tilt.mix, seedBase_e,
    J_smul, neg_smul]
  abel

theorem seedBase_N_deriv (t : ℝ) :
    HasDerivAt (fun s => (seedBase x s).N)
      (seedPace x t * (2 * (seedBase x t).N * (seedBase x t).M)) t :=
  Repeated.N_deriv x.property t

theorem seedBase_c_deriv (t : ℝ) :
    HasDerivAt (fun s => (seedBase x s).c)
      (seedPace x t * ((seedBase x t).lam * (seedBase x t).c)) t := by
  have h := seedInterior x t
  apply ((Repeated.a_deriv (x := x.val) t).div (Repeated.d_deriv t) h.d.ne').congr_deriv
  unfold seedPace seedBase seedVI at *
  generalize Repeated.vi (BianchiAttractor.orbit x t) = q at *
  have hd := h.d.ne'
  have he := h.delta.ne'
  simp only [Base.lam, Repeated.tilt, VI.prime, Repeated.pace, VI.N]
  field_simp
  unfold VI.delta
  ring

private theorem seed_B_cast (a : Base ℝ) (i : Fin 4) :
    a.toComplex.B i = (a.B i : ℂ) := by
  fin_cases i <;> simp [Base.B, Base.toComplex, Base.e, unmix, Transition.Tilt.mix, J, F]

theorem seedBase_U_deriv (t : ℝ) :
    HasDerivAt (fun s => (seedBase x s).U)
      (seedPace x t • (seedBase x t).B) t := by
  refine hasDerivAt_pi.mpr fun i => ?_
  have hi := hasDerivAt_pi.mp (Repeated.state_U x.property t) i
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hi
  simp only [Function.comp_def, Complex.reCLM_apply, Pi.smul_apply, smul_eq_mul,
    Repeated.state, Repeated.bg, Repeated.speed, seed_B_cast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hr
  simp only [Base.toComplex, Complex.ofReal_re] at hr
  exact hr

def seedGroupZ (t ξ : ℝ) : ℂ :=
  ⟨Real.exp (-4*ξ) * seedTwist x t, Real.exp (-4*ξ) * seedHeight x t⟩

theorem seedGroupZ_pos (t ξ : ℝ) : 0 < (seedGroupZ x t ξ).im :=
  mul_pos (Real.exp_pos _) (seedHeight_pos x t)

private theorem seed_pair_deriv {f g : ℝ → ℝ} {a b t : ℝ}
    (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun r => (⟨f r, g r⟩ : ℂ)) (⟨a,b⟩ : ℂ) t := by
  simp only [Complex.mk_eq_add_mul_I]
  exact hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)

/-- No areal denominators enter the time derivative at fixed group coordinate. -/
theorem seedGroupZ_time (t ξ : ℝ) :
    HasDerivAt (fun u => seedGroupZ x u ξ)
      ((seedGroupZ x t ξ).im * (⟨2 * Real.sqrt 3 * (seedVI x t).n,
        -2 * (1 + (seedVI x t).x)⟩ : ℂ)) t := by
  apply (seed_pair_deriv ((seedTwist_deriv x t).const_mul (Real.exp (-4*ξ)))
    ((seedHeight_deriv x t).const_mul (Real.exp (-4*ξ)))).congr_deriv
  apply Complex.ext <;> simp only [seedGroupZ, seedVI, Repeated.vi, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

theorem seedGroupZ_space (t ξ : ℝ) :
    HasDerivAt (seedGroupZ x t) (-4 * seedGroupZ x t ξ) ξ := by
  have he := ((hasDerivAt_id' ξ).const_mul (-4)).exp
  apply (seed_pair_deriv (he.mul_const (seedTwist x t))
    (he.mul_const (seedHeight x t))).congr_deriv
  apply Complex.ext <;> simp [seedGroupZ] <;> ring

def seedFields (t θ : ℝ) : Fields :=
  ⟨(seedBase x t).U, seedGroupZ x t (θ - seedPhase x t),
    Real.log (seedBase x t).N / 2, Real.log (seedBase x t).c⟩

@[simp] theorem seedFields_U (t θ : ℝ) : (seedFields x t θ).U = (seedBase x t).U := rfl

@[simp] theorem seedFields_c (t θ : ℝ) : (seedFields x t θ).c = (seedBase x t).c :=
  Real.exp_log (seedBase_c_pos x t)

@[simp] theorem seedFields_N (t θ : ℝ) : (seedFields x t θ).N = (seedBase x t).N := by
  simp only [Fields.N, seedFields, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact Real.exp_log (seedBase_N_pos x t)

@[simp] theorem seedFields_M (t θ : ℝ) : (seedFields x t θ).M = (seedBase x t).M := by
  rw [Fields.M, seedFields_N, seedFields_U]
  rfl

@[simp] theorem seedFields_flux (t θ : ℝ) :
    (seedFields x t θ).flux = (seedBase x t).c * (seedBase x t).M := seedBase_flux x t

theorem seedFields_pos (t θ : ℝ) : 0 < (seedFields x t θ).z.im :=
  seedGroupZ_pos x t _

def seedProfile : Profile :=
  fun p => seedFields x (seedTime x (p.1 - p.2)) p.2

@[simp] theorem seedProfile_point (t θ : ℝ) :
    seedProfile x (seedPoint x t θ) = seedFields x t θ := by
  simp [seedProfile, seedPoint]

def seedGroupPoint (t ξ : ℝ) : Domain := seedPoint x t (ξ + seedPhase x t)

@[simp] theorem seedProfile_group_z (t ξ : ℝ) :
    (seedProfile x (seedGroupPoint x t ξ)).z = seedGroupZ x t ξ := by
  rw [seedGroupPoint, seedProfile_point]
  simp [seedFields]

@[simp] theorem seedProfile_group_U (t ξ : ℝ) :
    (seedProfile x (seedGroupPoint x t ξ)).U = (seedBase x t).U := by
  rw [seedGroupPoint, seedProfile_point, seedFields_U]

end Nonlinear
