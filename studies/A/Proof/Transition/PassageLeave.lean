module
public import Transition.PassageBase
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Complex
open scoped Real Topology

/-! ## Balanced outgoing free coefficients

The f components scale by w/g, while p and b scale by g w. On the
high-frequency branch recompute both primitives from the scaled f,
using ξ = κ/g² and τ = 1/g². For κ ≤ 1 one can use the primitives
stored in the augmented vector directly.
-/

def outletData (hi : Bool) (ξ τ : ℝ) (a : Base ℂ) (x : Aug ℂ) : Aug ℂ :=
  let f := x.1
  if hi then
    (f, -dot a.U (J (mix a.e f)) / (2 * (a.c * freq ξ - τ * a.e * a.N / 2)),
      (f 2 + a.e * f 0) / (freq ξ * a.c))
  else x

def outletCoords (τ : ℝ) (a : Base ℂ) (x : Aug ℂ) : Vec ℂ :=
  ![x.2.2, x.1 0, x.1 3 - a.U 3 * τ * x.2.2, (2*x.2.1 + a.U 0*x.2.2) / a.U 3]

def outlet (hi : Bool) (m ξ τ : ℝ) (a : Points) (b : Table) (v : Uniform.Space) : Vec ℂ :=
  let d := (decode a).toComplex
  coefficients (m*τ) (frame b) (outletCoords τ d (outletData hi ξ τ d (Uniform.pack.symm v)))

private def dilateAug (g w : ℂ) (x : Aug ℂ) : Aug ℂ :=
  ((w/g) • x.1, g*w*x.2.1, g*w*x.2.2)

private def dilateCut (g w : ℂ) (y : Vec ℂ) : Vec ℂ :=
  ![g*w*y 0, w/g*y 1, w/g*y 2, g*w*y 3]

private lemma scaled_div {g : ℂ} (hg : g ≠ 0) (w z d : ℂ) :
    (w/g*z)/(d/g^2) = g*w*(z/d) := by
  rw [div_div_eq_mul_div, ← mul_div_assoc]
  congr 1
  field_simp

private lemma scaled_primitives {g : ℝ} (hg : g ≠ 0) (κ w : ℝ) (a : Base ℂ)
    (x : Aug ℂ) :
    outletData true (κ/g^2) (1/g^2) a (((w:ℂ)/g) • x) =
      dilateAug g w (a.augment (freq κ) (a.lift (freq κ) x.1)) := by
  have hn := ofReal_ne_zero.mpr hg
  have hb : 2 * (a.c * freq (κ/g^2) - ((1/g^2 : ℝ) : ℂ) * a.e * a.N / 2) =
      2 * a.coeff (freq κ) / (g:ℂ)^2 := by
    simp [freq,Base.coeff]
    ring
  have hp : freq (κ/g^2) * a.c = freq κ * a.c / (g:ℂ)^2 := by
    simp [freq]
    ring
  simp only [outletData, ite_true, Prod.smul_fst, mix_smul, J_smul, dot_smul, hb, hp,
    dilateAug, Base.augment, Base.f_lift, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · rw [← mul_neg, scaled_div hn]
    simp [Base.b,Base.lift,Base.read]
  · rw [mul_left_comm a.e, ← mul_add, scaled_div hn]

private lemma scaled_data {hi : Bool} {κ : ℝ} (hlo : hi = false → κ ≤ 1)
    (w : ℝ) (a : Base ℝ) (v : Uniform.Space) :
    outletData hi (unitFreq κ) (small κ) a.toComplex
      (Uniform.pack.symm ((w / zoom κ : ℝ) • v)) =
      dilateAug (zoom κ) w (retrieve hi a κ v) := by
  have hz : 0 < zoom κ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hs : max 1 κ = zoom κ ^ 2 :=
    (Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))).symm
  have hsm : Uniform.pack.symm ((w / zoom κ : ℝ) • v) =
      ((w:ℂ) / zoom κ) • Uniform.pack.symm v := by
    rw [← ofReal_div, ← map_smul]
    exact congrArg Uniform.pack.symm (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _)
  rw [hsm]
  cases hi
  · have hg : zoom κ = 1 := by rw [zoom, max_eq_left (hlo rfl), Real.sqrt_one]
    simp [hg,outletData,dilateAug,retrieve]
    rfl
  · rw [unitFreq, small, hs, scaled_primitives hz.ne']
    rfl

private lemma scaled_coords {g : ℝ} (hg : g ≠ 0) (w : ℝ) (a : Base ℂ) (x : Aug ℂ) :
    outletCoords (1/g^2) a (dilateAug g w x) = dilateCut g w (a.coords x) := by
  have hn := ofReal_ne_zero.mpr hg
  funext i
  fin_cases i <;> simp [outletCoords, dilateAug, dilateCut, Base.coords]
  · field_simp
  · ring

private lemma scaled_coefficients {g : ℝ} (hg : g ≠ 0) (m w : ℝ) (b : Frame) (y : Vec ℂ) :
    coefficients (m*(1/g^2)) (frame (table g w b)) (dilateCut g w y) =
      (w^2 : ℝ) • coefficients m b y := by
  have hn := ofReal_ne_zero.mpr hg
  have hw := ofReal_ne_zero.mpr wr_ne
  funext i
  fin_cases i <;> simp [coefficients,frame,table,dilateCut,Complex.real_smul] <;> field_simp

/-- The balanced map agrees with the exact extension at each finite
frequency, including either choice of branch at κ = 1. -/
theorem outlet_eq {hi : Bool} {κ : ℝ}
    (_hk : 0 < κ) (_hhi : hi = true → 1 ≤ κ) (hlo : hi = false → κ ≤ 1)
    (m w : ℝ) (a : Base ℝ) (b : Frame) (v : Uniform.Space) :
    outlet hi m (unitFreq κ) (small κ) (point a) (table (zoom κ) w b)
      ((w / zoom κ : ℝ) • v) = (w^2 : ℝ) • leave hi m κ a b v := by
  have hz : 0 < zoom κ := Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hs : small κ = 1 / zoom κ ^ 2 := by
    rw [small, zoom, Real.sq_sqrt (le_trans zero_le_one (le_max_left _ _))]
  simp only [outlet, decode_point, scaled_data hlo]
  rw [hs,scaled_coords hz.ne',scaled_coefficients hz.ne']
  rfl


private lemma continuous_coefficients :
    Continuous (fun p : ℝ × Table × Vec ℂ => coefficients p.1 (frame p.2.1) p.2.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coefficients,frame] <;> fun_prop

private lemma continuous_coords {m : ℝ} (hm : 0 < m) (t τ : ℝ) (x : Aug ℂ) :
    ContinuousAt (fun p : ℝ × Points × Aug ℂ =>
      outletCoords p.1 (decode p.2.1).toComplex p.2.2) (τ, point (ref m t), x) := by
  have hw : (ref m t).toComplex.U 3 ≠ 0 :=
    ofReal_ne_zero.mpr (mul_pos hm (inv_pos.mpr (Real.cosh_pos _))).ne'
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · simp [outletCoords]
    fun_prop
  · simp [outletCoords]
    fun_prop
  · simp [outletCoords,Base.toComplex,decode]
    fun_prop
  · simp only [outletCoords, Fin.reduceFinMk, Matrix.cons_val_three]
    refine ContinuousAt.div ?_ ?_ hw
    all_goals simp only [Base.toComplex,decode]; fun_prop

private lemma continuous_data {hi : Bool} {ξ : ℝ} (hξ : hi = true → ξ ≠ 0)
    (m t τ : ℝ) (x : Aug ℂ) :
    ContinuousAt (fun p : ℝ × ℝ × Points × Aug ℂ =>
      outletData hi p.1 p.2.1 (decode p.2.2.1).toComplex p.2.2.2) (ξ, τ, point (ref m t), x) := by
  cases hi
  · simp only [outletData, Bool.false_eq_true, ite_false]
    fun_prop
  · have hn := hξ rfl
    have hc : (ref m t).toComplex.c ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    have hw : freq ξ ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hn) I_ne_zero
    have hd : 2 * ((ref m t).toComplex.c * freq ξ - (τ:ℂ) * (ref m t).toComplex.e *
        (ref m t).toComplex.N / 2) ≠ 0 := by
      have ht : (ref m t).toComplex.N = 0 := by simp [ref,Base.toComplex]
      rw [ht, mul_zero, zero_div, sub_zero]
      exact mul_ne_zero (by norm_num) (mul_ne_zero hc hw)
    simp only [outletData,ite_true]
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk
      (ContinuousAt.div ?_ ?_ hd) (ContinuousAt.div ?_ ?_ (mul_ne_zero hw hc)))
    · fun_prop
    · simp [dot,J,mix,Base.toComplex,Base.e,decode]
      fun_prop
    all_goals simp only [freq,Base.toComplex,Base.e,decode]; fun_prop


variable {α : Type*} {l : Filter α}

private lemma data_limit {hi : Bool} {m t ξ₀ τ₀ : ℝ} {ξ τ : α → ℝ}
    {a : α → Points} {x : α → Aug ℂ} {x₀ : Aug ℂ}
    (hhi : hi = true → ξ₀ = 1) (hξ : Tendsto ξ l (𝓝 ξ₀)) (hτ : Tendsto τ l (𝓝 τ₀))
    (ha : Tendsto a l (𝓝 (point (ref m t)))) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => outletData hi (ξ i) (τ i) (decode (a i)).toComplex (x i)) l
      (𝓝 (outletData hi ξ₀ τ₀ (decode (point (ref m t))).toComplex x₀)) := by
  have hn : hi = true → ξ₀ ≠ 0 := fun h => (hhi h).symm ▸ one_ne_zero
  have H := (continuous_data hn m t τ₀ x₀).tendsto.comp
    (hξ.prodMk_nhds (hτ.prodMk_nhds (ha.prodMk_nhds hx)))
  simpa only [Function.comp_def] using H

private lemma coords_limit {m t τ₀ : ℝ} {τ : α → ℝ}
    {a : α → Points} {x : α → Aug ℂ} {x₀ : Aug ℂ}
    (hm : 0 < m) (hτ : Tendsto τ l (𝓝 τ₀))
    (ha : Tendsto a l (𝓝 (point (ref m t)))) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => outletCoords (τ i) (decode (a i)).toComplex (x i)) l
      (𝓝 (outletCoords τ₀ (decode (point (ref m t))).toComplex x₀)) := by
  have H := (continuous_coords hm t τ₀ x₀).tendsto.comp (hτ.prodMk_nhds (ha.prodMk_nhds hx))
  simpa only [Function.comp_def] using H

private lemma coefficient_limit {p₀ : ℝ} {p : α → ℝ} {b : α → Table} {b₀ : Table}
    {y : α → Vec ℂ} {y₀ : Vec ℂ} (hp : Tendsto p l (𝓝 p₀))
    (hb : Tendsto b l (𝓝 b₀)) (hy : Tendsto y l (𝓝 y₀)) :
    Tendsto (fun i => coefficients (p i) (frame (b i)) (y i)) l
      (𝓝 (coefficients p₀ (frame b₀) y₀)) := by
  have H := (continuous_coefficients.tendsto (p₀,b₀,y₀)).comp
    (hp.prodMk_nhds (hb.prodMk_nhds hy))
  simpa only [Function.comp_def] using H

private lemma unpack_limit {v : α → Uniform.Space} {v₀ : Uniform.Space}
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => Uniform.pack.symm (v i)) l (𝓝 (Uniform.pack.symm v₀)) := by
  have hp : Continuous Uniform.pack.symm :=
    Uniform.pack.symm.toLinearMap.continuous_of_finiteDimensional
  exact (hp.tendsto v₀).comp hv

/-- Continuity at the reference point. At low frequency no assumption
on the limiting ξ is needed. The high-frequency branch uses ξ = 1. -/
theorem tendsto_outlet {hi : Bool} {m t ξ₀ τ₀ : ℝ}
    {ξ τ : α → ℝ} {a : α → Points} {b : α → Table} {v : α → Uniform.Space}
    {b₀ : Table} {v₀ : Uniform.Space}
    (hm : 0 < m) (hhi : hi = true → ξ₀ = 1)
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hτ : Tendsto τ l (𝓝 τ₀))
    (ha : Tendsto a l (𝓝 (point (ref m t)))) (hb : Tendsto b l (𝓝 b₀))
    (hv : Tendsto v l (𝓝 v₀)) :
    Tendsto (fun i => outlet hi m (ξ i) (τ i) (a i) (b i) (v i)) l
      (𝓝 (outlet hi m ξ₀ τ₀ (point (ref m t)) b₀ v₀)) := by
  exact coefficient_limit (hτ.const_mul m) hb
    (coords_limit hm hτ ha (data_limit hhi hξ hτ ha (unpack_limit hv)))

end Transition.Passage
