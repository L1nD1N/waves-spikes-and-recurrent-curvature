module
public import Transition.Gain
public import Transition.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.PhysicalGain
open Tilt Gain Set Complex
open scoped Topology Real

/-! ## Four-component matched generator

The radius is exp(−t). We use the four gauge-reduced modes f, with the
auxiliary variable b fixed by the momentum equation. No bound on the
size of the physical speed c from above is needed along the interval.
-/

def radius (t : ℝ) := Real.exp (-t)

abbrev Near (a : Base ℝ) (t ε : ℝ) :=
  Uniform.Near a (radius t) (Uniform.taub (3/2) t) ε

theorem lower_add (a : Base ℂ) (ω : ℂ) (x y : Vec ℂ) :
    a.lower ω (x+y) = a.lower ω x + a.lower ω y := by
  have hr : a.read ω (x+y) = a.read ω x + a.read ω y := by
    simp only [Base.read, mix_add, J_add, dot_add, neg_add, add_div]
  simp only [Base.lower, Uniform.Fu_add, unmix_add, hr, mul_add, add_smul]
  abel

def block (a : Base ℝ) (t κ : ℝ) : Op := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2
      ((Uniform.clock a (radius t) : ℂ) • a.toComplex.lower (freq κ) x.ofLp)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      simp only [WithLp.ofLp_add, lower_add, smul_add]
    map_smul' := by
      intro r x
      apply WithLp.ofLp_injective
      simp only [WithLp.ofLp_smul, RingHom.id_apply, Base.lower_smul]
      rw [smul_comm] }

def generator (A : ℝ → Base ℝ) (L : ℝ) : ℝ → Op :=
  system L (fun t => block (A t) t (kappa L))

theorem generator_apply (A : ℝ → Base ℝ) (L t : ℝ) (x : E) :
    generator A L t x = WithLp.toLp 2
      ((A t).toComplex.matched (freq (kappa L)) (radius t) x.ofLp) := by
  have h : (Uniform.clock (A t) (radius t) : ℂ) =
      ((A t).toComplex.logRate (radius t))⁻¹ := by
    simp [Uniform.clock, Base.logRate, Base.toComplex, Base.e]
  have hw : I * (Wall.waveNumber (kappa L) t : ℂ) = freq (kappa L) * radius t := by
    rw [Wall.waveNumber, ofReal_mul, freq, radius]
    ring
  change WithLp.toLp 2 ((I * (Wall.waveNumber (kappa L) t : ℂ)) • J x.ofLp +
      (Uniform.clock (A t) (radius t) : ℂ) • (A t).toComplex.lower (freq (kappa L)) x.ofLp) = _
  rw [h, hw]
  rfl

/-- At every nonzero frequency the selected four components are realized
by a constrained jet with spatial gauge representative l = 0. -/
theorem admissible (a : Base ℝ) {κ : ℝ} (hk : κ ≠ 0) (hc : a.c ≠ 0) (x : E) :
    let b := a.toComplex
    let ω := freq κ
    b.lin ω (b.lift ω x.ofLp) = 0 ∧ b.f ω (b.lift ω x.ofLp) = x.ofLp :=
  ⟨a.toComplex.lin_lift _ (a.coeff_ne κ hk hc) _, a.toComplex.f_lift _ _⟩

theorem generator_jet (A : ℝ → Base ℝ) (L t : ℝ) (p : ℂ)
    (he : 1-(A t).e^2 ≠ 0) (hc : (A t).c ≠ 0) (hC : (A t).constraint = 0)
    {m : Mode ℂ} (hm : (A t).toComplex.lin (freq (kappa L)) m = 0) :
    let b := (A t).toComplex
    let ω := freq (kappa L)
    generator A L t (WithLp.toLp 2 (p • b.f ω m)) =
      WithLp.toLp 2 ((b.logRate (radius t))⁻¹ •
        ((ω*b.shiftRate*p) • b.f ω m + p • b.fDot ω m (b.rhs ω m))) := by
  have hk : kappa L ≠ 0 := (Real.exp_pos _).ne'
  dsimp only
  rw [generator_apply, WithLp.ofLp_toLp]
  congr 1
  exact ((A t).toComplex.matched_quotient _ _ p ((A t).toComplex_tilt he)
    (ofReal_ne_zero.mpr hc) (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (by rw [Base.toComplex_constraint, hC, ofReal_zero])
    ((A t).denom_ne _ hk) ((A t).coeff_ne _ hk hc) hm).symm

/-! ## Estimate via the six-component operator

The auxiliary coordinate b costs at most one inverse frequency. The
first four components of the augmented reference ignore b entirely.
-/

private theorem pack_eq (x : E) (b : ℂ) :
    ‖Uniform.pack (x.ofLp,b,0)‖^2 = ‖x‖^2 + ‖b‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Uniform.pack, Fin.sum_univ_succ, add_assoc]

private theorem pack_le (x : E) (b : ℂ) :
    ‖Uniform.pack (x.ofLp,b,0)‖ ≤ ‖x‖ + ‖b‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [pack_eq, add_sq]
  linarith only [mul_nonneg (norm_nonneg x) (norm_nonneg b)]

private theorem fst_le (x : Aug ℂ) :
    ‖(WithLp.toLp 2 x.1 : E)‖ ≤ ‖Uniform.pack x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Uniform.pack, Fin.sum_univ_succ]
  simp
  linarith only [sq_nonneg ‖x.2.1‖, sq_nonneg ‖x.2.2‖]

private theorem block_sub_le (a : Base ℝ) (t κ : ℝ) (x : E) :
    ‖(block a t κ - lower t) x‖ ≤
      ‖Uniform.actual a (radius t) κ - Uniform.reference (Uniform.taub (3/2) t)‖ *
        (‖x‖ + ‖a.toComplex.read (freq κ) x.ofLp‖) := by
  let b := a.toComplex.read (freq κ) x.ofLp
  let y : Aug ℂ := (x.ofLp,b,0)
  let V := Uniform.taub (3/2) t
  let B : Base ℂ := Base.toComplex ⟨V,1,0,0⟩
  let v := (Uniform.clock a (radius t) : ℂ) • a.toComplex.augLower (Uniform.sigma a κ) y
  let w := (1 : ℂ) • B.augLower 0 y
  have h : (Uniform.actual a (radius t) κ - Uniform.reference V) (Uniform.pack y) =
      Uniform.pack (v-w) := by
    rw [sub_apply, Uniform.actual, Uniform.reference, Uniform.block_pack,
      Uniform.block_pack, ← map_sub]
  have hu : B.U = (background t).U := by
    funext j
    fin_cases j <;> simp [B, V, Uniform.taub, background, Wave.bg, Base.toComplex]
  have hr : w.1 = Fu (background t).U 0 x.ofLp := by
    have hn : B.N = 0 := by simp [B, Base.toComplex]
    have he : B.e = 0 := by simp [B, Base.toComplex, Base.e]
    simp [w, Base.augLower, hn, he, hu, unmix, mix, y]
  have hf : (block a t κ - lower t) x = WithLp.toLp 2 (v-w).1 := by
    rw [Prod.fst_sub, hr]
    rfl
  rw [hf]
  refine (fst_le _).trans ?_
  rw [← h]
  exact ((Uniform.actual a (radius t) κ - Uniform.reference V).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (pack_le x b) (norm_nonneg _))

variable {a : Base ℝ} {t ε κ : ℝ}

theorem coeff_bound (hc : 1/2 ≤ a.c) (hk : 0 < κ) :
    κ/2 ≤ ‖a.toComplex.coeff (freq κ)‖ := by
  refine le_trans ?_ (abs_im_le_norm _)
  rw [Base.coeff_im]
  linarith only [le_abs_self (a.c * κ), mul_le_mul_of_nonneg_right hc hk.le]

theorem read_bound (h : Near a t ε) (hs : ε ≤ 1/2) (hc : 1/2 ≤ a.c)
    (hk : 0 < κ) (x : E) :
    ‖a.toComplex.read (freq κ) x.ofLp‖ ≤ 12 * ‖x‖ / κ := by
  have hu : ‖a.U‖ ≤ 2 := by
    have hV : ‖Uniform.taub (3/2) t‖ ≤ 3/2 := by
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3/2)] using Uniform.taub_le (3/2) t
    linarith only [norm_le_norm_sub_add a.U (Uniform.taub (3/2) t), h.shear, hs, hV]
  have he : ‖a.toComplex.e‖ ≤ 1/2 := by
    simpa [Base.toComplex, Base.e, ← ofReal_mul] using h.tilt.trans hs
  have hi (i : Fin 4) : ‖J x.ofLp i‖ ≤ ‖x‖ := by
    fin_cases i <;> simp [J] <;> exact PiLp.norm_apply_le x _
  have hb (i : Fin 4) : ‖a.toComplex.U i * J (mix a.toComplex.e x.ofLp) i‖ ≤ 3 * ‖x‖ := by
    have hu' : ‖a.toComplex.U i‖ ≤ 2 := by
      change ‖(a.U i : ℂ)‖ ≤ _
      rw [norm_real]
      exact (norm_le_pi_norm _ i).trans hu
    rw [norm_mul, mix, J_add, J_smul, J_J, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (mul_le_mul hu' (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
    rw [norm_mul]
    linarith only [hi i, mul_le_mul he (PiLp.norm_apply_le x i) (norm_nonneg _) (by norm_num)]
  rw [Base.read, norm_div, norm_neg, norm_mul, norm_ofNat]
  have hD : κ ≤ 2 * ‖a.toComplex.coeff (freq κ)‖ := by
    linarith only [coeff_bound hc hk]
  refine div_le_div₀ (by positivity) ?_ hk hD
  unfold dot
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) (hb 3)).trans ?_
  refine (add_le_add (add_le_add (norm_add_le _ _) (hb 2)) le_rfl).trans ?_
  linarith only [hb 0, hb 1]

theorem block_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Base ℝ} {t κ ε : ℝ},
      Near a t ε → ε ≤ 1/2 → 1/2 ≤ a.c → 0 < κ → κ ≤ 1 →
      ‖block a t κ - lower t‖ ≤ C * (ε / κ) := by
  obtain ⟨C,hC,h⟩ := Uniform.lower_bound (3/2)
  refine ⟨C * 13, by positivity, ?_⟩
  intro a t κ ε hh hs hc hk hk1
  have hV : ‖Uniform.taub (3/2) t‖ ≤ 3/2 := by
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3/2)] using Uniform.taub_le (3/2) t
  have hB := (h hV hh hs hk.ne').2.2
  have hε := hh.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  have hn : ‖x‖ ≤ ‖x‖ / κ := le_div_self (norm_nonneg _) hk hk1
  refine (block_sub_le a t κ x).trans ?_
  refine (mul_le_mul hB (add_le_add hn (read_bound hh hs hc hk x))
    (by positivity) (by positivity)).trans_eq ?_
  ring

theorem tilt_regular (h : Near a t ε) (hs : ε ≤ 1/2) : 3/4 ≤ 1 - a.e^2 := by
  have hl : a.e^2 ≤ (1/2)^2 := sq_le_sq.mpr ((h.tilt.trans hs).trans (le_abs_self _))
  linarith only [hl]

theorem speed_bound (h : Near a t ε) (hs : ε ≤ 1/2) (ht : t ≤ 0) : 1/2 ≤ a.c := by
  have hd := abs_le.mp h.time
  have hp : 0 < Uniform.clock a (radius t) := by linarith
  have hc : a.c ≠ 0 := by
    intro he
    simp [Uniform.clock, Base.logRate, he] at hp
  have he : a.c * Uniform.clock a (radius t) = (1-a.e^2)*radius t := by
    rw [Uniform.clock, Base.logRate, inv_div, mul_div_cancel₀ _ hc]
  have hr : 1 ≤ radius t := Real.one_le_exp_iff.mpr (neg_nonneg.mpr ht)
  apply le_of_mul_le_mul_right _ hp
  rw [he]
  have hh := tilt_regular h hs
  linarith only [mul_le_mul_of_nonneg_left hr (show 0 ≤ 1-a.e^2 by linarith), hh, hs, hd.2]

theorem speed_crest (h : Near a 0 ε) (hs : ε ≤ 1/2) : |a.c - 1| ≤ 3*ε := by
  have hc := speed_bound h hs le_rfl
  have he : a.c * Uniform.clock a (radius 0) = 1-a.e^2 := by
    rw [Uniform.clock, Base.logRate, inv_div, mul_div_cancel₀ _ (show a.c ≠ 0 by linarith)]
    simp [radius]
  have hd := abs_le.mp h.time
  have hc' : a.c ≤ 2 := by
    nlinarith only [hc, he, sq_nonneg a.e, show 1/2 ≤ Uniform.clock a (radius 0) by linarith]
  have hε := h.nonneg
  have he' : a.e^2 ≤ ε^2 := sq_le_sq.mpr (h.tilt.trans (le_abs_self _))
  have heq : a.c - 1 = a.c * (1-Uniform.clock a (radius 0)) - a.e^2 := by linarith only [he]
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ a.c by linarith), abs_sub_comm, abs_of_nonneg (sq_nonneg a.e)]
  nlinarith only [mul_le_mul hc' h.time (abs_nonneg _) (by norm_num), he', hs, hε]

structure Regular (A : ℝ → Base ℝ) (s : Set ℝ) : Prop where
  shear : ContinuousOn (fun t => (A t).U) s
  speed : ContinuousOn (fun t => (A t).c) s
  slope : ContinuousOn (fun t => (A t).h) s
  twist : ContinuousOn (fun t => (A t).N) s

private theorem cont_J {s : Set ℝ} {f : ℝ → Vec ℂ} (h : ContinuousOn f s) :
    ContinuousOn (fun t => J (f t)) s := by
  rw [continuousOn_pi] at h ⊢
  intro i
  fin_cases i <;> simp [J] <;> exact h _

private theorem cont_unmix {s : Set ℝ} {f : ℝ → Vec ℂ} {e : ℝ → ℂ}
    (h : ContinuousOn f s) (he : ContinuousOn e s) (hn : ∀ t ∈ s, 1-e t^2 ≠ 0) :
    ContinuousOn (fun t => unmix (e t) (f t)) s :=
  ((continuousOn_const.sub (he.pow 2)).inv₀ hn).smul (h.add (he.neg.smul (cont_J h)))

theorem block_continuous {A : ℝ → Base ℝ} {s : Set ℝ}
    (h : Regular A s) (he : ∀ t ∈ s, 1-(A t).e^2 ≠ 0) (hc : ∀ t ∈ s, (A t).c ≠ 0)
    (hk : κ ≠ 0) :
    ContinuousOn (fun t => block (A t) t κ) s := by
  apply continuousOn_clm_apply.mpr
  intro x
  let B := fun t => (A t).toComplex
  have hu : ContinuousOn (fun t => (B t).U) s := by
    rw [continuousOn_pi]
    intro i
    exact continuous_ofReal.comp_continuousOn (continuousOn_pi.mp h.shear i)
  have hn : ContinuousOn (fun t => (B t).N) s := continuous_ofReal.comp_continuousOn h.twist
  have hh : ContinuousOn (fun t => (B t).h) s := continuous_ofReal.comp_continuousOn h.slope
  have hv : ContinuousOn (fun t => (B t).c) s := continuous_ofReal.comp_continuousOn h.speed
  have ht : ContinuousOn (fun t => (B t).e) s := hh.mul hv
  have hne (t) (ht : t ∈ s) : 1-(B t).e^2 ≠ 0 := (A t).toComplex_tilt (he t ht)
  have hV : ContinuousOn (fun t => B t |>.coeff (freq κ)) s :=
    (hv.mul continuousOn_const).sub ((ht.mul hn).div_const _)
  have hD : ContinuousOn (fun t => B t |>.denom (freq κ)) s :=
    continuousOn_const.add (hh.mul ((hn.div_const _).sub continuousOn_const))
  have hσ : ContinuousOn (fun t => (B t).h / (B t).denom (freq κ)) s :=
    hh.div hD (fun t _ => (A t).denom_ne κ hk)
  have h1 : ContinuousOn (fun t => Fu (B t).U (B t).N x.ofLp) s := by
    rw [continuousOn_pi] at hu ⊢
    intro i
    fin_cases i <;> simp [Fu] <;> fun_prop
  have h2 : ContinuousOn (fun t => F (B t).U (B t).N) s := by
    rw [continuousOn_pi] at hu ⊢
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have h3 : ContinuousOn (fun t => J (mix (B t).e x.ofLp)) s :=
    cont_J (continuousOn_const.add (ht.smul continuousOn_const))
  have h4 : ContinuousOn (fun t => (B t).read (freq κ) x.ofLp) s := by
    rw [continuousOn_pi] at hu h3
    refine ContinuousOn.div ?_ (continuousOn_const.mul hV) (fun t ht =>
      mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) ((A t).coeff_ne κ hk (hc t ht)))
    unfold dot
    fun_prop
  have hl : ContinuousOn (fun t => (B t).lower (freq κ) x.ofLp) s :=
    (cont_unmix h1 ht hne).add ((hn.mul h4).smul
      ((cont_unmix hu ht hne).sub (hσ.smul (cont_unmix h2 ht hne))))
  have hr : ContinuousOn (fun t => Uniform.clock (A t) (radius t)) s := by
    simp only [Uniform.clock, Base.logRate, inv_div]
    refine ContinuousOn.div ?_ h.speed hc
    exact (continuousOn_const.sub ((h.slope.mul h.speed).pow 2)).mul
      ((Real.continuous_exp.comp continuous_id.neg).continuousOn)
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm.continuous.comp_continuousOn
    ((continuous_ofReal.comp_continuousOn hr).smul hl)

end Transition.PhysicalGain
