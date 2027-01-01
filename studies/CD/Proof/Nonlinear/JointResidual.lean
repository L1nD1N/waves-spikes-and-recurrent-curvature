module

public import Nonlinear.JointInvariant
public import Nonlinear.JointMixed

/-! Exact angular momentum cancellation in the areal coordinates.
All partial derivatives are actual coordinate derivatives of the solution
and the spatial error is differentiated before any norm estimate. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers Filter
open scoped Topology

variable (f : Profile) (p : Domain)

def slope := spatial (ω f) p
def momentum := W f p / (C f p * Λ f p)
def correction := ratio f p / slope f p
def source := Y f p ^ 2 / (C f p * slope f p)
def twistRate := Λ f p * W f p

def residual :=
  (W f p ^ 2 - E f (Z f) p) / (C f p * slope f p) +
    X f p * spatial (twistRate f) p / (C f p * slope f p ^ 2)

def corrected := momentum f p - spatial (correction f) p

/-- Only these scalar differentiability hypotheses are needed to commute
the two derivatives. They can hold locally about each point. -/
structure Regular : Prop where
  solves : ∀ᶠ q in 𝓝 p, SolutionAt f q
  x : ContDiffAt ℝ 2 (X f) p
  c : ContDiffAt ℝ 2 (C f) p
  w : ContDiffAt ℝ 3 (ω f) p
  nz : slope f p ≠ 0

variable {f p}

theorem Regular.slope_smooth (h : Regular f p) : ContDiffAt ℝ 2 (slope f) p :=
  spatial_smooth (n := 2) (h.w.of_le (by norm_num))

theorem Regular.eventually (h : Regular f p) : ∀ᶠ q in 𝓝 p, Regular f q := by
  filter_upwards [eventually_eventually_nhds.mpr h.solves, h.x.eventually (by simp),
    h.c.eventually (by simp), h.w.eventually (by simp),
    h.slope_smooth.continuousAt.eventually_ne h.nz] with q hq h₁ h₂ h₃ h₄
  exact ⟨hq,h₁,h₂,h₃,h₄⟩

theorem Regular.here (h : Regular f p) : SolutionAt f p := h.solves.self_of_nhds

theorem Regular.correction_smooth (h : Regular f p) :
    ContDiffAt ℝ 2 (correction f) p :=
  (h.x.div h.c (C_pos f p).ne').div h.slope_smooth h.nz

theorem slope_eq (hf : SolutionAt f p) :
    slope f p = Λ f p * Y f p / (f p).c := (rates hf).so.deriv

theorem slope_time (h : Regular f p) :
    TimeAt (slope f) p (spatial (twistRate f) p) := by
  have he : D (ω f) =ᶠ[𝓝 p] twistRate f :=
    h.solves.mono fun _ hq => (rates hq).do'.deriv
  exact (mixed (h.w.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3))).1.congr_deriv
    (spatial_congr he)

theorem source_eq (hf : SolutionAt f p) (ho : slope f p ≠ 0) :
    source f p = Real.exp (-p.1) * (Y f p / Λ f p) := by
  have hΛ := (rates hf).pos.ne'
  have hc : (f p).c ≠ 0 := (Real.exp_pos _).ne'
  rw [source, div_eq_iff (mul_ne_zero (C_pos f p).ne' ho), slope_eq hf]
  rw [c_eq, C]
  rw [Real.exp_neg]
  field_simp

/-- The first equality in (14) already holds at a single solution point. -/
theorem momentum_time (hf : SolutionAt f p) :
    TimeAt (momentum f) p
      (Real.exp (-p.1) * spatial (fun q => Y f q / Λ f q) p) := by
  have h := rates hf
  have hC := (C_pos f p).ne'
  have hΛ := h.pos.ne'
  have hc : (f p).c ≠ 0 := (Real.exp_pos _).ne'
  have he := (h.sy.div h.sh hΛ).deriv
  change spatial (fun q => Y f q / Λ f q) p = _ at he
  apply (h.dw.div (h.dc.mul h.dh) (mul_ne_zero hC hΛ)).congr_deriv
  rw [he]
  simp only [Pi.mul_apply, E, C, Real.exp_neg]
  field_simp
  ring

theorem momentum_source (h : Regular f p) :
    TimeAt (momentum f) p (spatial (source f) p) ∧
    SpaceAt (source f) p (spatial (source f) p) := by
  have hr := rates h.here
  have he : ∀ᶠ θ in 𝓝 p.2, source f (p.1,θ) =
      Real.exp (-p.1) * (Y f (p.1,θ) / Λ f (p.1,θ)) :=
    ((continuousAt_const.prodMk_nhds continuousAt_id).eventually h.eventually).mono
      fun _ hq => source_eq hq.here hq.nz
  have hh : SpaceAt (source f) p
      (Real.exp (-p.1) * spatial (fun q => Y f q / Λ f q) p) :=
    ((hr.sy.div hr.sh hr.pos.ne').differentiableAt.hasDerivAt.const_mul
      (Real.exp (-p.1))).congr_of_eventuallyEq he
  exact ⟨(momentum_time h.here).congr_deriv hh.deriv.symm, hh.differentiableAt.hasDerivAt⟩

theorem correction_time (h : Regular f p) :
    TimeAt (correction f) p (source f p - residual f p) := by
  have hr := rates h.here
  have hc := (C_pos f p).ne'
  have ho := h.nz
  apply ((hr.dx.div hr.dc hc).div (slope_time h) ho).congr_deriv
  simp only [Pi.div_apply, source, residual, errX]
  field_simp
  ring

/-- The surviving term in the second line of (14). No smallness
assumption is made on N or on any of the spatial derivatives. -/
theorem cancellation (h : Regular f p) :
    TimeAt (corrected f) p (spatial (residual f) p) := by
  have he : residual f =ᶠ[𝓝 p] fun q => source f q - D (correction f) q := by
    filter_upwards [h.eventually] with q hq
    have hh : D (correction f) q = _ := (correction_time hq).deriv
    rw [hh, sub_sub_cancel]
  have hm := mixed h.correction_smooth
  apply ((momentum_source h).1.sub hm.1).congr_deriv
  rw [spatial_congr he]
  exact ((momentum_source h).2.sub hm.2).deriv.symm

end Nonlinear.Joint
