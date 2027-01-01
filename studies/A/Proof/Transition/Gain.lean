module
public import Transition.Measured
public import Transition.Interface
public import Transition.InterfaceExist
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Transition.Gain
open Set Filter Wall Wave
open scoped Topology Real

abbrev E := EuclideanSpace ℂ (Fin 4)

/-! ## The exact mode in the Hilbert space used for comparison

The frequency is z(t) = κ exp(-t). The fields below are the four
components of the constrained Wave solution, in the Euclidean norm.
The signed readout acts on this four-component space after eliminating
the auxiliary scalar by the linear momentum constraint.
-/

open Complex
abbrev Op := E →L[ℂ] E
abbrev Probe := E →L[ℝ] ℝ

def principal : Op := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 (Tilt.J x.ofLp)
    map_add' := fun x y => congrArg (WithLp.toLp 2) (Tilt.J_add x.ofLp y.ofLp)
    map_smul' := fun r x => congrArg (WithLp.toLp 2) (Tilt.J_smul x.ofLp r) }

theorem selfAdjoint : IsSelfAdjoint principal := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (WithLp.toLp 2 (Tilt.J x.ofLp) : E) y =
    inner ℂ x (WithLp.toLp 2 (Tilt.J y.ofLp) : E)
  simp only [PiLp.inner_apply, Fin.sum_univ_four]
  simp [Tilt.J, add_assoc, add_comm, add_left_comm]

def background (t : ℝ) :=
  bg (3/2) (taubT (3/2) t) (taubS (3/2) t)

def lower (t : ℝ) : Op := LinearMap.toContinuousLinearMap
  { toFun := fun x => WithLp.toLp 2 (Tilt.Fu (background t).U 0 x.ofLp)
    map_add' := by
      intro x y
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;> simp [Tilt.Fu] <;> ring
    map_smul' := fun r x => congrArg (WithLp.toLp 2) (Tilt.Fu_smul (background t).U 0 r x.ofLp) }

def reference (κ t : ℝ) : E := WithLp.toLp 2 (state κ t).1

theorem generator_eq (κ t : ℝ) (x : E) :
    fourierGenerator principal (waveNumber κ) lower t x =
      WithLp.toLp 2 (gen (3/2) (taubT (3/2) t) (taubS (3/2) t)
        (waveNumber κ t) x.ofLp) := rfl

theorem reference_solves {κ : ℝ} (hκ : 0 < κ) (a b : ℝ) :
    SolvesOn (fourierGenerator principal (waveNumber κ) lower) (reference κ) a b := by
  apply SolvesOn.of_hasDerivAt
  intro t _
  have hd : HasDerivAt (fun s => (state κ s).1)
      (((bg (3/2) (taubT (3/2) t) (taubS (3/2) t)).rhs
        (I * waveNumber κ t) (state κ t)).1) t := ((one_pass.1 κ hκ).2 t).2.fst
  rw [rhs_of_bg] at hd
  rw [generator_eq]
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℂ)).symm
  exact e.hasFDerivAt.comp_hasDerivAt t hd

/-- The expression at κ ≠ 0 extends by continuity at κ = 0. -/
def amplitude (κ : ℝ) : E →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  { toFun := fun x => I * κ * (x 0 + 3/2 * x 3) + 18/25 * (x 2 + 3/2 * x 1)
    map_add' := by intro x y; simp; ring
    map_smul' := by intro r x; simp; ring }

def probe (κ : ℝ) : Probe :=
  (-imCLM).comp ((amplitude κ).restrictScalars ℝ)

theorem probe_apply (κ : ℝ) (x : E) :
    probe κ x = -(I * κ * (x 0 + 3/2 * x 3) + 18/25 * (x 2 + 3/2 * x 1)).im := rfl

theorem probe_reduced {κ : ℝ} (hκ : 0 < κ) (x : E) :
    probe κ x = -(Readout.reduced (bg (3/2) 0 1) (I * κ) x.ofLp).im := by
  have hn : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ.ne'
  rw [probe_apply, Readout.reduced, energy_crest, clock_crest]
  congr 2
  simp [bg, Readout.phiFirst, Tilt.dot, Tilt.J, Tilt.Base.e, hn]
  ring

theorem probe_signal {κ : ℝ} (hκ : 0 < κ) :
    probe κ (reference κ 0) = signal κ := by
  let a := bg (3/2) 0 1
  let f := (state κ 0).1
  let g := (state κ 0).2.1
  have hm : a.lin (I * κ) (state κ 0) = 0 := by
    simpa [a, taubT, taubS, waveNumber] using ((one_pass.1 κ hκ).2 0).1
  have hn : I * (κ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hκ.ne')
  have hd : I * (κ : ℂ) - a.h*a.N/2 ≠ 0 := by simpa [a, bg] using hn
  have hg : a.c*(I * κ-a.h*a.N/2)*g + Tilt.dot a.U (Tilt.J f + a.e • f)/2 = 0 := by
    simpa [Tilt.Base.lin, Tilt.Base.coeff, Tilt.mix, a, bg, Tilt.Base.e, f, g] using hm
  rw [probe_reduced hκ, reference, WithLp.ofLp_toLp]
  have h := Readout.eliminate a hn (by simp [a, bg]) hd f g hg
  change -(Readout.reduced a (I * κ) f).im = _
  rw [← h]
  rfl

private theorem row_bound (x : E) (i j : Fin 4) :
    ‖x i + 3/2 * x j‖ ≤ 5/2 * ‖x‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_div]
  norm_num
  linarith only [PiLp.norm_apply_le x i, PiLp.norm_apply_le x j]

theorem probe_bound {κ : ℝ} (hκ : 0 ≤ κ) (h1 : κ ≤ 1) :
    ‖probe κ‖ ≤ 5 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [probe_apply, Real.norm_eq_abs, abs_neg]
  refine (abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
  rw [norm_mul, norm_mul I, norm_I, norm_real, Real.norm_eq_abs, abs_of_nonneg hκ, one_mul,
    norm_mul (18/25 : ℂ), norm_div]
  have h := mul_le_of_le_one_left (norm_nonneg (x 0 + 3/2 * x 3)) h1
  norm_num
  linarith only [row_bound x 0 3, row_bound x 2 1, norm_nonneg x, h]

private theorem stretch_bound (S : ℝ) (hS : |S| ≤ 1) (r : ℝ) :
    |3/2 * S * r| ≤ 3/2 * |r| := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3/2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) hS) (abs_nonneg _)

private theorem embed_bounds (y : Quad) (S : ℝ) (hS : |S| ≤ 1)
    (hy : 1/2 ≤ ‖y‖ ∧ ‖y‖ ≤ 7) :
    let v : E := WithLp.toLp 2 (embed (3/2) S 1 y)
    1/5 ≤ ‖v‖ ∧ ‖v‖ ≤ 35 := by
  intro v
  have hn : ‖v 0‖ = |y 1| ∧ ‖v 1‖ = |y 3| ∧ ‖v 2‖ = |y 0| ∧
      ‖v 3‖ = |y 2 + 3/2 * S * y 0| := by
    simp [v, embed]
    simpa using Complex.norm_real (y 2 + 3/2 * S * y 0)
  obtain ⟨h0, h1, h2, h3⟩ := hn
  have hv := stretch_bound S hS (y 0)
  constructor
  · have hi (j : Fin 4) : ‖v j‖ ≤ ‖v‖ := PiLp.norm_apply_le v j
    have hu : ‖y‖ ≤ 5/2 * ‖v‖ := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro j
      rw [Real.norm_eq_abs]
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linarith only [hi 2, h2, norm_nonneg v]
      · linarith only [hi 0, h0, norm_nonneg v]
      · have hb : |y 2| ≤ |y 2 + 3/2 * S * y 0| + |3/2 * S * y 0| := by
          simpa using abs_sub (y 2 + 3/2 * S * y 0) (3/2 * S * y 0)
        linarith only [hi 2, hi 3, h2, h3, hb, hv]
      · linarith only [hi 1, h1, norm_nonneg v]
    linarith only [hu, hy.1]
  · have hi (j : Fin 4) : |y j| ≤ 7 := (norm_le_pi_norm y j).trans hy.2
    have hv' (j : Fin 4) : ‖v j‖ ^ 2 ≤ (35/2 : ℝ) ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr
      fin_cases j
      · exact h0.trans_le ((hi 1).trans (by norm_num))
      · exact h1.trans_le ((hi 3).trans (by norm_num))
      · exact h2.trans_le ((hi 0).trans (by norm_num))
      · refine h3.trans_le ((abs_add_le _ _).trans ?_)
        linarith only [hv, hi 0, hi 2]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    linarith only [hv' 0, hv' 1, hv' 2, hv' 3]

theorem input_bounds (L : ℝ) :
    1/5 ≤ ‖reference (Real.exp (-L)) (-L)‖ ∧ ‖reference (Real.exp (-L)) (-L)‖ ≤ 35 := by
  let κ := Real.exp (-L)
  have he : Real.log κ = -L := Real.log_exp _
  have hb := (one_pass.1 κ (Real.exp_pos _)).1
  rw [he] at hb
  have hf : waveNumber κ (-L) = 1 := by rw [← he]; exact Crest.frequency_log (Real.exp_pos _)
  have hs : |taubS (3/2) (-L)| ≤ 1 := by
    nlinarith only [sq_abs (taubS (3/2) (-L)), taub_unit (3/2) (-L),
      sq_nonneg (taubT (3/2) (-L))]
  change 1/5 ≤ ‖(WithLp.toLp 2 (embed (3/2) (taubS (3/2) (-L)) (waveNumber κ (-L))
      (data κ (-L))) : E)‖ ∧
    ‖(WithLp.toLp 2 (embed (3/2) (taubS (3/2) (-L)) (waveNumber κ (-L))
      (data κ (-L))) : E)‖ ≤ 35
  rw [hf]
  exact embed_bounds _ _ hs hb

private theorem sq_pair (x : E) (i j : Fin 4) (a b : ℝ)
    (hx : ‖x i‖ ^ 2 + ‖x j‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ‖(a : ℂ) * x i + (b : ℂ) * x j‖ ^ 2 ≤ (a ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by
  calc
    _ ≤ (‖(a : ℂ) * x i‖ + ‖(b : ℂ) * x j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_add_le _ _)
    _ ≤ (a ^ 2 + b ^ 2) * (‖x i‖ ^ 2 + ‖x j‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have h := sq_nonneg (|a| * ‖x j‖ - |b| * ‖x i‖)
      rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h
      rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs]
      linarith only [h]
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

private theorem sq_single (x : E) (i : Fin 4) (a : ℝ) :
    ‖(a : ℂ) * x i‖ ^ 2 ≤ a ^ 2 * ‖x‖ ^ 2 := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (PiLp.norm_apply_le x i)) (sq_nonneg _)

/-- The Hilbert–Schmidt norm squared of the exact lower order term is
31/2 − 3T − 9T² ≤ 63/4 for every time, independently of the frequency. -/
theorem lower_bound (t : ℝ) : ‖lower t‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let T := taubT (3/2) t
  let S := taubS (3/2) t
  have hx : ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    linarith only [sq_nonneg ‖x 0‖, sq_nonneg ‖x 3‖]
  have hy : ‖x 3‖ ^ 2 + ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    linarith only [sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  have h0 := sq_single x 3 (-3*S)
  have h1 := sq_pair x 1 2 (-1 + 3/2*T) (3/2*S) hx
  have h2 := sq_single x 2 (-1)
  have h3 := sq_pair x 3 0 (-(3/2)*T) (3/2*S) hy
  have eq : lower t x = (WithLp.toLp 2
      ![((-3*S : ℝ) : ℂ)*x 3, ((-1+3/2*T : ℝ) : ℂ)*x 1 + ((3/2*S : ℝ) : ℂ)*x 2,
        ((-1 : ℝ) : ℂ)*x 2, ((-(3/2)*T : ℝ) : ℂ)*x 3 + ((3/2*S : ℝ) : ℂ)*x 0] : E) := by
    change WithLp.toLp 2 (Tilt.Fu (bg (3/2) T S).U 0 x.ofLp) = _
    apply WithLp.ofLp_injective
    funext j
    fin_cases j <;> simp [Tilt.Fu, bg]
    left
    ring
  have hcoef : (-3*S)^2 + ((-1+3/2*T)^2+(3/2*S)^2) + (-1)^2 +
      ((-(3/2)*T)^2+(3/2*S)^2) ≤ 4^2 := by
    have hu : S^2 + T^2 = 1 := taub_unit _ _
    linarith only [hu, sq_nonneg (3*T + 1/2)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, mul_pow]
  exact (add_le_add (add_le_add (add_le_add h0 h1) h2) h3).trans
    (by simpa only [add_mul] using mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x‖))

theorem lower_continuous : Continuous lower := by
  apply continuous_clm_apply.mpr
  intro x
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 4 => ℂ)).symm
  have ht : Continuous (taubT (3/2)) := continuous_iff_continuousAt.mpr fun t =>
    (taub_profile (3/2) (κ := 1) one_ne_zero t).dT.continuousAt
  have hs : Continuous (taubS (3/2)) := continuous_iff_continuousAt.mpr fun t =>
    (taub_profile (3/2) (κ := 1) one_ne_zero t).dS.continuousAt
  have h : Continuous (fun t => Tilt.Fu (background t).U 0 x.ofLp) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [Tilt.Fu, background, bg] <;> fun_prop
  exact e.continuous.comp h

/-! ## Perturbed one-pass equations -/

def kappa (L : ℝ) := Real.exp (-L)
def incoming (L : ℝ) := reference (kappa L) (-L)

theorem incoming_eq (L : ℝ) :
    incoming L = WithLp.toLp 2 (state (Real.exp (-L)) (-L)).1 := rfl

theorem initial_frequency (L : ℝ) : waveNumber (kappa L) (-L) = 1 := by
  rw [waveNumber, kappa, neg_neg, ← Real.exp_add, neg_add_cancel, Real.exp_zero]

def system (L : ℝ) (A : ℝ → Op) :=
  fourierGenerator principal (waveNumber (kappa L)) A

theorem system_continuous {L : ℝ} {A : ℝ → Op} (hc : ContinuousOn A (Icc (-L) 0)) :
    ContinuousOn (system L A) (Icc (-L) 0) := by
  have hw : Continuous (waveNumber (kappa L)) := by unfold waveNumber; fun_prop
  have h : Continuous (fun s => (I * (waveNumber (kappa L) s : ℂ)) • principal) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hw)).smul continuous_const
  exact h.continuousOn.add hc

private theorem scale (L : ℝ) : ‖√(kappa L)‖ ≤ Real.exp ((-1/2) * L) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
  rw [kappa, Real.sq_sqrt (Real.exp_pos _).le, sq, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

variable {L δ : ℕ → ℝ} {A : ℕ → ℝ → Op} {u : ℕ → ℝ → E} {R : ℕ → Probe}

/-- Stability of the signed crest measurement for the specific order
three-halves mode. The hypotheses bound errors in the coefficient,
observation operator and initial vector. No error of the output is assumed. -/
theorem scaled_gain
    (hlim : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hδ : ∀ n, δ n ∈ Icc 0 1)
    (hd : Tendsto (fun n => δ n * Real.exp (5 * L n)) atTop (𝓝 0))
    (hA : ∀ n, ∀ t ∈ Ico (-L n) 0, ‖A n t - lower t‖ ≤ δ n)
    (hR : ∀ n, ‖R n - probe (kappa (L n))‖ ≤ δ n)
    (hu : ∀ n, SolvesOn (system (L n) (A n)) (u n) (-L n) 0)
    (hx : ∀ n, ‖u n (-L n) - incoming (L n)‖ ≤ δ n) :
    Tendsto (fun n => √(kappa (L n)) * R n (u n 0)) atTop (𝓝 (111/50)) ∧
    Tendsto (fun n => R n (u n 0)) atTop atTop := by
  have hp (n) : 0 < kappa (L n) := Real.exp_pos _
  have hk : Tendsto (fun n => kappa (L n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp hlim,
      Eventually.of_forall hp⟩
  have href : Tendsto (fun n => √(kappa (L n)) • probe (kappa (L n))
      (reference (kappa (L n)) 0)) atTop (𝓝 (111/50 : ℝ)) := by
    apply (one_pass.2.1.comp hk).congr
    intro n
    rw [Function.comp_apply, smul_eq_mul, probe_signal (hp n)]
  have ha (n) (t) (ht : t ∈ Ico (-L n) 0) : ‖A n t‖ ≤ 5 := by
    refine (norm_le_norm_sub_add (A n t) (lower t)).trans ?_
    linarith only [hA n t ht, (hδ n).2, lower_bound t]
  have hr (n) : ‖R n‖ ≤ 6 := by
    refine (norm_le_norm_sub_add (R n) (probe (kappa (L n)))).trans ?_
    have hb := probe_bound (hp n).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hL n)))
    linarith only [hR n, (hδ n).2, hb]
  have hs : Tendsto (fun n => √(kappa (L n)) * R n (u n 0)) atTop (𝓝 (111/50)) := by
    refine tendsto_fourier_readout (K := 5) (M := 35) (N := 6) (γ := -1/2) (η := 1/2)
      (L := L) (δ := δ) (P := principal) (ξ := fun n => waveNumber (kappa (L n)))
      (A := A) (B := fun _ => lower) (R := R) (S := fun n => probe (kappa (L n)))
      (u := u) (v := fun n => reference (kappa (L n))) (w := fun n => √(kappa (L n)))
      selfAdjoint hL ha (fun _ t _ => (lower_bound t).trans (by norm_num))
      (fun n => (hδ n).1) hA hu (fun n => reference_solves (hp n) _ _)
      (by norm_num) (by norm_num) (fun n => (input_bounds (L n)).2)
      (fun n => (hx n).trans (le_mul_of_one_le_right (hδ n).1 (by norm_num))) hr
      (fun n => (hR n).trans (le_mul_of_one_le_right (hδ n).1 (by norm_num)))
      (fun n => scale (L n)) (by norm_num) ?_ href
    norm_num
    exact hd
  have hz : Tendsto (fun n => √(kappa (L n))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => Real.sqrt_pos.mpr (hp n)⟩
    simpa using (tendsto_nhdsWithin_iff.mp hk).1.sqrt
  refine ⟨hs, ?_⟩
  apply ((tendsto_inv_nhdsGT_zero.comp hz).atTop_mul_pos (by norm_num) hs).congr
  intro n
  exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hp n)).ne' _

/-- Continuous actual coefficients yield a transfer on each finite
window, with the scaled limit and divergence for the chosen inputs. -/
theorem exists_gain {x : ℕ → E}
    (hlim : Tendsto L atTop atTop) (hL : ∀ n, 0 ≤ L n)
    (hδ : ∀ n, δ n ∈ Icc 0 1)
    (hd : Tendsto (fun n => δ n * Real.exp (5 * L n)) atTop (𝓝 0))
    (hc : ∀ n, ContinuousOn (A n) (Icc (-L n) 0))
    (hA : ∀ n, ∀ t ∈ Ico (-L n) 0, ‖A n t - lower t‖ ≤ δ n)
    (hR : ∀ n, ‖R n - probe (kappa (L n))‖ ≤ δ n)
    (hx : ∀ n, ‖x n - incoming (L n)‖ ≤ δ n) :
    ∃ U : ℕ → ℝ → Op, (∀ n, IsTransfer (system (L n) (A n)) (U n) (-L n) 0) ∧
      Tendsto (fun n => √(kappa (L n)) * R n (U n 0 (x n))) atTop (𝓝 (111/50)) ∧
      Tendsto (fun n => R n (U n 0 (x n))) atTop atTop := by
  choose U hU using fun n => exists_transfer (neg_nonpos.mpr (hL n)) (system_continuous (hc n))
  refine ⟨U, hU, scaled_gain (u := fun n t => U n t (x n)) hlim hL hδ hd hA hR
    (fun n => (hU n).solves (x n)) ?_⟩
  intro n
  rw [(hU n).initial, ContinuousLinearMap.id_apply]
  exact hx n

end Transition.Gain
