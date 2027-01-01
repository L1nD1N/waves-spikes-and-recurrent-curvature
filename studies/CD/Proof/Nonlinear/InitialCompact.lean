module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Compact convergence of spatial derivatives for smooth families.
Smoothness is needed only at the limiting parameter and spatial points. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ → F}

/-- Spatial differentiation preserves joint smoothness at the point. -/
theorem spatial_smooth {p : E × ℝ} (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) p)
    (k : ℕ) :
    ContDiffAt ℝ ⊤ (fun z : E × ℝ => iteratedDeriv k (f z.1) z.2) p := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero, Function.uncurry_def] using hf
  | succ k ih =>
    let g : E × ℝ → ℝ → F := fun z => iteratedDeriv k (f z.1)
    have hs : ContDiffAt ℝ ⊤ (Function.uncurry g) (p, p.2) := by
      exact ih.comp (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    have hd := ContDiffAt.fderiv (f := g) (g := Prod.snd) (m := ⊤) hs contDiffAt_snd le_top
    simp only [iteratedDeriv_succ, deriv]
    exact hd.clm_apply contDiffAt_const

/-- Derivatives of each fixed order converge uniformly on every compact
set along arbitrary nets of parameters converging to the given one. -/
theorem spatial_uniform {ι : Type*} {l : Filter ι} {y : ι → E} {x : E}
    (hy : Tendsto y l (𝓝 x)) (k : ℕ) {K : Set ℝ} (hK : IsCompact K)
    (hf : ∀ ξ ∈ K, ContDiffAt ℝ ⊤ (Function.uncurry f) (x, ξ)) :
    TendstoUniformlyOn (fun i => iteratedDeriv k (f (y i))) (iteratedDeriv k (f x)) l K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
  intro ξ hξ
  have ht : Tendsto (fun v : ι × ℝ => v.2) (l ×ˢ 𝓝[K] ξ) (𝓝 ξ) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hs := (spatial_smooth (hf ξ hξ) k).continuousAt.tendsto
  exact ((hs.comp (tendsto_const_nhds.prodMk_nhds ht)).prodMk_nhds
    (hs.comp ((hy.comp tendsto_fst).prodMk_nhds ht))).mono_right (nhds_le_uniformity _)

end Nonlinear
