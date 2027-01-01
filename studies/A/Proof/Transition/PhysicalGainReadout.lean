module
public import Transition.PhysicalGainBase
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.PhysicalGain
open Tilt Gain Set Complex Readout Metric
open scoped Topology Real

/-! ## The signed crest readout

In the momentum-eliminated observation the apparently singular factor
ω/(ω−hN/2) is exactly 1 + e q/2, where q = N/(c ω−e N/2). We use q as
an independent argument of a smooth family near the limiting crest.
-/

abbrev Param := Vec ℂ × ℂ × ℂ × ℂ × ℂ

def parameters (a : Base ℝ) (κ : ℝ) : Param :=
  (a.toComplex.U, a.toComplex.e, a.toComplex.N, freq κ * a.toComplex.c,
    a.toComplex.N / a.toComplex.coeff (freq κ))

def baseline (κ : ℝ) : Param := ((Wave.bg (3/2) 0 1).U, 0, 0, freq κ, 0)

def formal (p : Param) : Base ℂ := ⟨p.1, 1, p.2.1, p.2.2.1⟩

def formula (p : Param) (f : Vec ℂ) :=
  p.2.2.2.1 * phiFirst p.1 f - phiRate (formal p) / chiRate (formal p) *
    (f 2 + p.2.1 * f 0 + (1 + p.2.1 * p.2.2.2.2 / 2) * dot p.1 (J f + p.2.1 • f))

def family (p : Param) : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => formula p x.ofLp
    map_add' := by
      intro x y
      simp only [formula, phiFirst, WithLp.ofLp_add, dot_add, J_add, smul_add,
        Pi.add_apply]
      ring
    map_smul' := by
      intro r x
      simp only [formula, phiFirst, WithLp.ofLp_smul, dot_add, J_smul, dot_smul,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring }

def signed (p : Param) : Probe :=
  (-imCLM).comp ((family p).restrictScalars ℝ)

def sample (a : Base ℝ) (κ : ℝ) : Probe := signed (parameters a κ)

private theorem ratio (a : Base ℂ) (ω : ℂ) (hd : a.coeff ω ≠ 0) :
    1 + a.e * (a.N / a.coeff ω) / 2 = ω / (ω-a.h*a.N/2) := by
  have he : a.coeff ω = a.c * (ω-a.h*a.N/2) := by unfold Base.coeff Base.e; ring
  have hn := mul_ne_zero_iff.mp (he ▸ hd : a.c * (ω-a.h*a.N/2) ≠ 0)
  rw [he, Base.e]
  have hc := hn.1
  have hh := hn.2
  generalize heq : ω-a.h*a.N/2 = d at hh ⊢
  field_simp
  linear_combination -2 * heq

theorem sample_eq (a : Base ℝ) {κ : ℝ} (hk : κ ≠ 0) (hc : a.c ≠ 0) (x : E) :
    sample a κ x = -(reduced a.toComplex (freq κ) x.ofLp).im := by
  change -(formula (parameters a κ) x.ofLp).im = _
  rw [formula, parameters]
  dsimp only
  rw [ratio _ _ (a.coeff_ne κ hk hc)]
  simp only [reduced, phiRate, chiRate, Base.B, Base.M, formal, Base.e, mul_one]

theorem signed_baseline {κ : ℝ} (hk : 0 < κ) : signed (baseline κ) = probe κ := by
  apply ContinuousLinearMap.ext
  intro x
  rw [probe_reduced hk]
  change -(formula (baseline κ) x.ofLp).im = _
  have hn : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hk.ne'
  simp [formula, baseline, formal, Wave.bg, reduced, Base.e, freq, hn, mul_comm I]

theorem chi_ne {a : Base ℝ} (hN : a.N ≤ 1) : chiRate a.toComplex ≠ 0 := by
  have hp : 0 < chiRate a := by
    rw [chi_rate_eq, dot]
    nlinarith only [hN, sq_nonneg (a.U 0 + 1), sq_nonneg (a.U 1),
      sq_nonneg (a.U 2), sq_nonneg (a.U 3)]
  have he : chiRate a.toComplex = Complex.ofReal (chiRate a) := by
    simp [chi_rate_eq, Base.toComplex, dot]
  rw [he]
  exact ofReal_ne_zero.mpr hp.ne'

theorem observed_lift (a : Base ℝ) {κ : ℝ} (hk : κ ≠ 0) (hc : a.c ≠ 0) (x : E) :
    let b := a.toComplex
    let ω := freq κ
    sample a κ x = -(observed b ω x.ofLp (b.read ω x.ofLp) 0).im := by
  let b := a.toComplex
  let ω := freq κ
  have hw : ω ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero
  have hD := a.coeff_ne κ hk hc
  have he : b.coeff ω = b.c * (ω-b.h*b.N/2) := by unfold Base.coeff Base.e; ring
  have hd := mul_ne_zero_iff.mp (he ▸ hD : b.c * (ω-b.h*b.N/2) ≠ 0)
  have hl := b.lin_lift ω hD x.ofLp
  simp only [Base.lift, Base.lin, mix, J_add, J_smul, J_J, he, mul_zero, sub_zero] at hl
  dsimp only
  rw [sample_eq a hk hc, eliminate b hw hd.1 hd.2 _ _ hl]

/-- The measured scalar is unchanged when passing from a physical
constrained jet to its spatial gauge representative. -/
theorem observed_jet (a : Base ℝ) {κ : ℝ} (hk : κ ≠ 0) (hc : a.c ≠ 0)
    (he : 1-a.e^2 ≠ 0) (hN : a.N ≤ 1) (hz : a.U 2 + a.e*a.U 0 = -4*a.e)
    (hC : a.constraint = 0) {m : Mode ℂ} (hm : a.toComplex.lin (freq κ) m = 0) :
    let b := a.toComplex
    let ω := freq κ
    sample a κ (WithLp.toLp 2 (b.f ω m)) = -(observed b ω m.1 m.2.1 m.2.2).im := by
  let b := a.toComplex
  let ω := freq κ
  have hw : ω ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hk) I_ne_zero
  have hZ : b.U 2 + b.e*b.U 0 = -4*b.e := by
    simpa [b, Base.toComplex, Base.e] using congrArg Complex.ofReal hz
  have hcc : b.constraint = 0 := by rw [Base.toComplex_constraint, hC, ofReal_zero]
  have hD := a.coeff_ne κ hk hc
  have hd := a.denom_ne κ hk
  have ht := a.toComplex_tilt he
  have h := gauge_invariant b hw (ofReal_ne_zero.mpr hc) ht hZ (chi_ne hN)
    m.1 m.2.1 m.2.2 (m.2.2 / b.denom ω)
  have hz' : m.2.2 - (ω+b.h*b.lam)*(m.2.2/b.denom ω) = 0 :=
    sub_eq_zero.mpr (mul_div_cancel₀ _ hd).symm
  rw [hz', mul_comm b.h (m.2.2/b.denom ω), mul_smul, mul_assoc] at h
  dsimp only
  rw [observed_lift a hk hc, WithLp.ofLp_toLp, ← b.b_eq_read ω ht hcc hd hD hm]
  exact congrArg (fun z : ℂ => -z.im) h

private theorem smooth_B :
    ContDiffAt ℂ 1 (fun p => (formal p).B) (baseline 0) := by
  have hf : ContDiffAt ℂ 1 (fun p : Param => F p.1 p.2.2.1) (baseline 0) := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have hj : ContDiffAt ℂ 1 (fun p : Param => J (F p.1 p.2.2.1)) (baseline 0) := by
    rw [contDiffAt_pi] at hf ⊢
    intro i
    fin_cases i <;> simp [J] <;> exact hf _
  have he : ContDiffAt ℂ 1 (fun p : Param => p.2.1) (baseline 0) := by fun_prop
  have hi : ContDiffAt ℂ 1 (fun p : Param => (1-p.2.1^2)⁻¹) (baseline 0) := by
    apply ContDiffAt.inv _ (by simp [baseline])
    fun_prop
  simp only [Base.B, formal, Base.e, mul_one]
  exact hi.smul (hf.add (he.neg.smul hj))

theorem smooth_family : ContDiffAt ℂ 1 family (baseline 0) := by
  have hχ : chiRate (formal (baseline 0)) ≠ 0 := by
    change chiRate (Wave.bg (3/2) 0 1) ≠ 0
    rw [Wave.clock_crest]
    norm_num
  have hφ : ContDiffAt ℂ 1 (fun p => phiRate (formal p)) (baseline 0) := by
    have H := contDiffAt_pi.mp smooth_B
    change ContDiffAt ℂ 1 (fun p => phiFirst p.1 (formal p).B) (baseline 0)
    simp only [phiFirst, dot]
    fun_prop
  have hr : ContDiffAt ℂ 1 (fun p => phiRate (formal p) / chiRate (formal p)) (baseline 0) := by
    refine hφ.div ?_ hχ
    simp only [chiRate, Base.M, formal, dot]
    fun_prop
  rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
  intro x
  rw [contDiffWithinAt_univ]
  change ContDiffAt ℂ 1 (fun p => formula p x.ofLp) (baseline 0)
  unfold formula
  refine ContDiffAt.sub ?_ (hr.mul ?_)
  · simp only [phiFirst, dot]
    fun_prop
  · simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

theorem parameter_bound {a : Base ℝ} {κ ε : ℝ} (h : Near a 0 ε) (hs : ε ≤ 1/2)
    (hk : 0 < κ) (hk1 : κ ≤ 1) : ‖parameters a κ - baseline κ‖ ≤ 3 * (ε/κ) := by
  have hc := speed_bound h hs le_rfl
  have hp := h.nonneg
  have hd : ε ≤ ε/κ := le_div_self hp hk hk1
  have hh : ε ≤ 3 * (ε/κ) := by linarith
  have hU : (fun i => (Uniform.taub (3/2) 0 i : ℂ)) = (Wave.bg (3/2) 0 1).U := by
    funext j
    fin_cases j <;> simp [Uniform.taub, Wave.bg, Wall.taubT, Wall.taubS]
  have hu := h.dist κ
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, Uniform.parameters,
    Uniform.baseline, hU] at hu
  simp only [Prod.norm_def, max_le_iff, Prod.fst_sub, Prod.snd_sub, parameters, baseline, sub_zero]
  refine ⟨hu.1.trans hh, ?_, ?_, ?_, ?_⟩
  · have he : ‖a.toComplex.e‖ ≤ ε := by
      simpa [Base.toComplex, Base.e, ← ofReal_mul] using h.tilt
    exact he.trans hh
  · simpa [Base.toComplex] using h.twist.trans hh
  · rw [← mul_sub_one, norm_mul]
    have he : ‖freq κ‖ = κ := by simp [freq, abs_of_pos hk]
    have hv : ‖a.toComplex.c - 1‖ = |a.c - 1| := by
      rw [← Real.norm_eq_abs, ← norm_real]
      simp [Base.toComplex]
    rw [he, hv]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans
      ((speed_crest h hs).trans (by linarith))
  · rw [norm_div]
    have hn : ‖a.toComplex.N‖ ≤ ε := by simpa [Base.toComplex] using h.twist
    refine (div_le_div₀ hp hn (by positivity) (coeff_bound hc hk)).trans ?_
    have he : ε / (κ/2) = 2 * (ε/κ) := by ring
    rw [he]
    linarith

theorem baseline_dist {κ : ℝ} (hk : 0 < κ) : ‖baseline κ - baseline 0‖ = κ := by
  simp [Prod.norm_def, baseline, freq, abs_of_pos hk, hk.le]

theorem signed_le (p q : Param) : ‖signed p - signed q‖ ≤ ‖family p - family q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖-(family p x).im - -(family q x).im‖ ≤ _
  rw [neg_sub_neg, norm_sub_rev, ← sub_im]
  exact (abs_im_le_norm _).trans ((family p - family q).le_opNorm x)

/-- A local uniform bound in the low-frequency regime. Both constants
are chosen before ε and κ. -/
theorem sample_bound :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ {a : Base ℝ} {κ ε : ℝ},
      Near a 0 ε → ε ≤ 1/2 → 0 < κ → κ ≤ 1 → κ < r → ε/κ < r →
      ‖sample a κ - probe κ‖ ≤ C * (ε/κ) := by
  obtain ⟨K,s,hs,hK⟩ := smooth_family.exists_lipschitzOnWith
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨K*3+1,r/4,by positivity,by positivity,?_⟩
  intro a κ ε h hε hk hk1 hkr hδ
  have hp := parameter_bound h hε hk hk1
  have hq : baseline κ ∈ s := hr' (by
    rw [Metric.mem_ball, dist_eq_norm, baseline_dist hk]
    linarith)
  have hA : parameters a κ ∈ s := hr' (by
    rw [Metric.mem_ball]
    refine (dist_triangle _ (baseline κ) _).trans_lt ?_
    rw [dist_eq_norm, dist_eq_norm, baseline_dist hk]
    linarith)
  rw [sample, ← signed_baseline hk]
  refine (signed_le _ _).trans ((hK.norm_sub_le hA hq).trans ?_)
  refine (mul_le_mul_of_nonneg_left hp K.coe_nonneg).trans ?_
  linarith only [div_nonneg h.nonneg hk.le]

end Transition.PhysicalGain
