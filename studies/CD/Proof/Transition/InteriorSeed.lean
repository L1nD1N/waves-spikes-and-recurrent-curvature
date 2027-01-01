module
public import Transition.InteriorSeedBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.InteriorSeed
open Filter Set Tilt
open scoped Topology

/-! # A curve of exact interior data through every positive Taub center

Set r = b = t. Momentum at x = −1 fixes a = 2tn. The Gauss equation
then gives (1+4t²)n² = nRef²−2t². We use the positive square root
and take t to zero through positive values. -/

def rad (m t : ℝ) := (nRef m ^ 2 - 2*t^2)/(1+4*t^2)

def curve (m t : ℝ) : VI :=
  ⟨-1,dRef m,t,t,Real.sqrt (rad m t),2*t*Real.sqrt (rad m t)⟩

theorem curve_momentum (m t : ℝ) : (curve m t).momentum = 0 := by
  simp only [VI.momentum, curve]
  ring

theorem curve_gauss (m t : ℝ) (hr : 0 ≤ rad m t) : (curve m t).G = 0 := by
  have H := Real.sq_sqrt hr
  rw [rad, eq_div_iff (by positivity)] at H
  simp only [VI.G,VI.z,curve,rad]
  linear_combination 3*H + 3*nRef_sq m

variable {m ε : ℝ}

theorem curve_zero (hm : 0 < m) : curve m 0 = target m := by
  simp [curve,target,rad,Real.sqrt_sq (nRef_pos hm).le]

theorem curve_limit (hm : 0 < m) :
    Tendsto (fun t => (curve m t).n) (𝓝[>] 0) (𝓝 (nRef m)) := by
  have H : ContinuousAt (fun t => (curve m t).n) 0 := by
    simp only [curve, rad]
    fun_prop (disch := positivity)
  have he := H.continuousWithinAt (s := Ioi 0)
  rw [ContinuousWithinAt, curve_zero hm] at he
  exact he

theorem eventually_candidate (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Candidate m ε (curve m t) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hn := curve_limit hm
  have ha : Tendsto (fun t => (curve m t).a) (𝓝[>] 0) (𝓝 0) := by
    have H := (ht.const_mul 2).mul hn
    rw [mul_zero, zero_mul] at H
    exact H
  have hr : Tendsto (fun t => (curve m t).r^2) (𝓝[>] 0) (𝓝 0) := by
    have H := ht.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at H
    exact H
  have hc := close_of_tendsto (Q := curve m) tendsto_const_nhds tendsto_const_nhds
    ht hn ha hr hε
  have hb : Tendsto (fun t => budget m (curve m t)) (𝓝[>] 0) (𝓝 0) := by
    have H := ha.add hr
    rw [zero_add] at H
    simpa [curve,budget,Pi.add_def] using H
  have hp := nRef_pos hm
  have hn' := hn.eventually (lt_mem_nhds (show nRef m/2 < nRef m by linarith))
  have hb' := hb.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin,hn',hb',hc] with t ht' hnt hbt hct
  change 0 < t at ht'
  change nRef m/2 < (curve m t).n at hnt
  have hnpos : 0 < (curve m t).n := by linarith
  have hrad : 0 < rad m t := Real.sqrt_pos.mp hnpos
  refine ⟨hct,curve_gauss m t hrad.le,curve_momentum m t,rfl,rfl,ht',?_,hnt.le,
    hnpos,le_of_lt hbt⟩
  exact mul_pos (mul_pos (by norm_num) ht') hnpos

/-- At every positive slope there are constrained vacuum interior data
at arbitrarily small error and strictly positive twist strength. -/
theorem exists_seed (hm : 0 < m) (hε : 0 < ε) : ∃ q : VI, Candidate m ε q := by
  obtain ⟨t,ht⟩ := (eventually_candidate hm hε).exists
  exact ⟨curve m t,ht⟩

/-- The slope used by the central gain estimate. -/
theorem exists_three_halves (hε : 0 < ε) : ∃ q : VI, Candidate (3/2) ε q :=
  exists_seed (by norm_num) hε

end Transition.InteriorSeed
