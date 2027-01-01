module

public import Nonlinear.JointBase
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Commutation of the actual coordinate derivatives at a smooth point.
There is no such commutation assumption on the normalized E derivative. -/

@[expose] public section
noncomputable section

namespace Nonlinear.Joint

open Ehlers Filter
open scoped Topology

variable {p : Domain} {g h : Scalar}

private theorem tline (p : Domain) :
    HasDerivAt (fun t => (t, p.2)) ((1,0) : Domain) p.1 :=
  (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)

private theorem sline (p : Domain) :
    HasDerivAt (fun θ => (p.1, θ)) ((0,1) : Domain) p.2 :=
  (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2)

theorem spatial_congr (he : g =ᶠ[𝓝 p] h) : spatial g p = spatial h p := by
  apply Filter.EventuallyEq.deriv_eq
  exact (sline p).continuousAt.tendsto.eventually he

theorem spatial_smooth {n : ℕ} (hg : ContDiffAt ℝ (n + 1) g p) :
    ContDiffAt ℝ n (spatial g) p := by
  have hd : ContDiffAt ℝ n (fun q => fderiv ℝ g q ((0,1) : Domain)) p :=
    hg.fderiv_right_succ.clm_apply contDiffAt_const
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually (by simp)] with q hq
  have hf := hq.differentiableAt (by simp)
  exact (hf.hasFDerivAt.comp_hasDerivAt q.2 (sline q)).deriv

private theorem line_eval {a : ℝ} {F : ℝ → Domain} {v : Domain}
    (hdf : DifferentiableAt ℝ (fderiv ℝ g) p) (hF : HasDerivAt F v a)
    (w : Domain) (he : p = F a) :
    HasDerivAt (fun t => fderiv ℝ g (F t) w) (fderiv ℝ (fderiv ℝ g) p v w) a := by
  subst p
  have hh : HasDerivAt (fun t => fderiv ℝ g (F t)) (fderiv ℝ (fderiv ℝ g) (F a) v) a :=
    hdf.hasFDerivAt.comp_hasDerivAt a hF
  simpa only [map_zero, add_zero] using hh.clm_apply (hasDerivAt_const a w)

/-- D∂θg = ∂θDg with both mixed derivatives existing. -/
theorem mixed (hg : ContDiffAt ℝ 2 g p) :
    TimeAt (spatial g) p (spatial (D g) p) ∧ SpaceAt (D g) p (spatial (D g) p) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) p :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g q :=
    (hg.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have ht : TimeAt (spatial g) p (fderiv ℝ (fderiv ℝ g) p (1,0) (0,1)) := by
    have hh := line_eval hdf (tline p) (0,1) rfl
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [(tline p).continuousAt.tendsto.eventually he] with t hp
    exact (hp.hasFDerivAt.comp_hasDerivAt p.2 (sline (t,p.2))).deriv
  have hs : SpaceAt (D g) p (fderiv ℝ (fderiv ℝ g) p (0,1) (1,0)) := by
    have hh := line_eval hdf (sline p) (1,0) rfl
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [(sline p).continuousAt.tendsto.eventually he] with θ hp
    exact (hp.hasFDerivAt.comp_hasDerivAt p.1 (tline (p.1,θ))).deriv
  rw [spatial, hs.deriv]
  exact ⟨ht.congr_deriv ((hg.isSymmSndFDerivAt (by simp)).eq _ _), hs⟩

end Nonlinear.Joint
