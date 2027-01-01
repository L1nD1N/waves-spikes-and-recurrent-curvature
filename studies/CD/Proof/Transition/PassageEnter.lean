module
public import Transition.PassageBase
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter
open scoped Topology

/-! # The rescaled incoming interface

The position rows of the two jets have the weight g w and the derivative
rows have w/g. With τ = 1/g², the factors of τ at the two position slots
absorb every occurrence of the frequency. Thus the formula extends to
τ = 0 without dividing by the frequency or by τ.
-/

def incomingRows (m τ : ℝ) (b : Table) (u : Coeff) : Vec ℂ :=
  embed (free false (m*τ) (expand (frame b) u))

def incomingChart (a : Base ℂ) (ω τ : ℂ) (x : Vec ℂ) : Aug ℂ :=
  let fw := x 2 + a.U 3*τ*x 0
  let g := (a.U 3*x 3 - a.U 0*x 0)/2
  let y := (1-a.e^2)*a.U 2*x 1 + (a.U 0+a.e*a.U 2)*ω*a.c*x 0 +
    (a.U 1+a.e*a.U 3)*fw + (2*ω*a.c-τ*a.e*a.N)*g
  (![x 1, -y/a.pivot, ω*a.c*x 0-a.e*x 1, fw], τ*g, τ*x 0)

def inlet (m ξ τ : ℝ) (a : Points) (b : Table) (u : Coeff) : Uniform.Space :=
  Uniform.pack (incomingChart (decode a).toComplex (freq ξ) τ (incomingRows m τ b u))

private def positions (τ : ℂ) (x : Vec ℂ) : Vec ℂ :=
  ![τ*x 0,x 1,x 2,τ*x 3]

private theorem chart_eq (a : Base ℂ) (ω τ : ℂ) (x : Vec ℂ) :
    incomingChart a (ω*τ) τ x = a.fromCoords ω (positions τ x) := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i <;> simp [incomingChart, Base.fromCoords, positions, Base.yNumerator] <;> ring
  · simp [incomingChart, Base.fromCoords, positions]
    ring

private theorem scale_chart (a : Base ℂ) (ω r : ℂ) (x : Vec ℂ) :
    a.fromCoords ω (r • x) = r • a.fromCoords ω x := by
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i <;> simp [Base.fromCoords, Base.yNumerator] <;> ring
  · simp [Base.fromCoords]
    ring

private theorem scale_rows (m τ g w : ℝ) (b : Frame) (u : Coeff)
    (h : τ*(g*w) = w/g) :
    positions τ (incomingRows m τ (table g w b) u) =
      ((w/g : ℝ) : ℂ) • embed (free false m (expand b u)) := by
  have H := congrArg Complex.ofReal h
  simp only [Complex.ofReal_mul,Complex.ofReal_div] at H
  funext i
  fin_cases i <;> simp [positions, incomingRows, table, frame, embed, free, expand, Pair.eval]
  · linear_combination ((u 0 : ℂ)*b.zero.J.val+(u 1 : ℂ)*b.zero.Y.val)*H
  · ring
  · linear_combination (m : ℂ)*((u 2 : ℂ)*b.trans.J.val+(u 3 : ℂ)*b.trans.Y.val)*H
  · linear_combination -((u 2 : ℂ)*b.trans.J.val+(u 3 : ℂ)*b.trans.Y.val)*H

/-- The factor holds for every real weight, including zero, and every
real frequency. No invertibility of the frame is required. -/
theorem inlet_eq (m κ w : ℝ) (a : Base ℝ) (b : Frame) (u : Coeff) :
    inlet m (unitFreq κ) (small κ) (point a) (table (zoom κ) w b) u =
      (w / zoom κ : ℝ) • enter m κ a b u := by
  have hk : 0 < max 1 κ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg : 0 < zoom κ := Real.sqrt_pos.mpr hk
  have hg' : zoom κ ^ 2 = max 1 κ := Real.sq_sqrt hk.le
  have hs : small κ * (zoom κ*w) = w/zoom κ := by
    rw [small, ←hg']
    field_simp
  have hw : freq (unitFreq κ) = freq κ * small κ := by
    simp [freq,unitFreq,small]
    ring
  rw [inlet,decode_point,hw,chart_eq,scale_rows m _ _ _ b u hs,scale_chart,map_smul,enter]
  exact Complex.coe_smul _ _

private abbrev Input := ℝ × ℝ × Points × Table

private theorem continuous_rows (m : ℝ) (u : Coeff) :
    Continuous (fun p : Input => incomingRows m p.2.1 p.2.2.2 u) := by
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [incomingRows, frame, embed, free, expand, Pair.eval] <;> fun_prop

private theorem continuous_chart (m : ℝ) (u : Coeff) (p : Input)
    (hv : (decode p.2.2.1).toComplex.pivot ≠ 0) :
    ContinuousAt (fun z : Input =>
      incomingChart (decode z.2.2.1).toComplex (freq z.1) z.2.1
        (incomingRows m z.2.1 z.2.2.2 u)) p := by
  have hx := continuous_pi_iff.mp (continuous_rows m u)
  have hp : ContinuousAt (fun z : Input => (decode z.2.2.1).toComplex.pivot) p := by
    simp only [Base.pivot,Base.e,Base.toComplex,decode]
    fun_prop
  unfold incomingChart
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_)
  · rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact (hx 1).continuousAt
    · refine ContinuousAt.div ?_ hp hv
      simp only [Base.e,Base.toComplex,decode,freq]
      fun_prop
    · simp [Base.e,Base.toComplex,decode,freq]
      fun_prop
    · simp [Base.toComplex,decode]
      fun_prop
  · simp only [Base.toComplex,decode]
    fun_prop
  · fun_prop

/-- A nonzero Taub W suffices at the limit. The approximating points,
weights and tables need not satisfy any extra equations. -/
theorem tendsto_inlet {m t : ℝ} (hm : 0 < m)
    {l : Filter ℕ} {ξ τ : ℕ → ℝ} {a : ℕ → Points} {b : ℕ → Table}
    {ξ₀ τ₀ : ℝ} {b₀ : Table}
    (hξ : Tendsto ξ l (𝓝 ξ₀)) (hτ : Tendsto τ l (𝓝 τ₀))
    (ha : Tendsto a l (𝓝 (point (ref m t)))) (hb : Tendsto b l (𝓝 b₀))
    (u : Coeff) :
    Tendsto (fun n => inlet m (ξ n) (τ n) (a n) (b n) u) l
      (𝓝 (inlet m ξ₀ τ₀ (point (ref m t)) b₀ u)) := by
  have hv : (decode (point (ref m t))).toComplex.pivot ≠ 0 := by
    have hc : Complex.cosh ((m:ℂ)*t) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    simp [ref,decode_point,Base.toComplex,Base.pivot,Base.e,Uniform.taub,
      Wall.taubS, hm.ne',hc]
  have H := continuous_chart m u (ξ₀,τ₀,point (ref m t),b₀) hv
  have ht := H.tendsto.comp (hξ.prodMk_nhds (hτ.prodMk_nhds (ha.prodMk_nhds hb)))
  exact pack_continuous.continuousAt.tendsto.comp ht
  where
    pack_continuous : Continuous Uniform.pack :=
      Uniform.pack.toLinearMap.continuous_of_finiteDimensional

end Transition.Passage
