module
public import Bianchi32.FreeMap
public import Bianchi32.JacFlow
public import Mathlib.Analysis.Calculus.ImplicitContDiff

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Local regularity of the crossing time. The implicit equation uses
the actual ratio flow, including its initial datum as a variable. -/

variable {a : Face} {d : Data} {L M B c s t : ℝ}

theorem scalar_invertible {u : ℝ} (hu : u ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℝ u).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℝ u⁻¹)
  all_goals
    apply ContinuousLinearMap.ext
    intro z
    simp [smul_eq_mul,hu]

theorem implicit_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} {x : E} {u : ℝ}
    (hf : ContDiffAt ℝ 1 f (x,t)) (ht : HasDerivAt (fun s => f (x,s)) u t) (hu : u ≠ 0) :
    ∃ τ : E → ℝ, ContDiffAt ℝ 1 τ x ∧ τ x = t ∧
      (∀ᶠ y in 𝓝 x, f (y,τ y) = f (x,t)) ∧
      ∀ᶠ z in 𝓝 (x,t), f z = f (x,t) ↔ τ z.1 = z.2 := by
  have hc : HasFDerivAt (fun r : ℝ => (x,r)) (ContinuousLinearMap.inr ℝ E ℝ) t :=
    (hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)
  have he : ((fderiv ℝ f (x,t)).comp (ContinuousLinearMap.inr ℝ E ℝ)).IsInvertible := by
    have hh := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp t hc).unique ht.hasFDerivAt
    rw [hh]
    exact scalar_invertible hu
  exact ⟨hf.implicitFunction one_ne_zero he,hf.contDiffAt_implicitFunction one_ne_zero he,
    hf.implicitFunction_apply_self one_ne_zero he,hf.eventually_apply_implicitFunction one_ne_zero he,
    hf.eventually_apply_eq_iff_implicitFunction one_ne_zero he⟩

theorem log_smooth (d : Data) (t : ℝ) (i : Wall) :
    ContDiffAt ℝ 1 (fun z : Vec × ℝ => coord i (walls (orbit z.1 z.2))) (d.val,t) := by
  have h := contDiff_orbit_joint.contDiffAt (x := (d.val,t))
  have a (k : Fin 6) : ContDiffAt ℝ 1 (fun z : Vec × ℝ => orbit z.1 z.2 k) (d.val,t) :=
    (show ContDiff ℝ 1 (fun q : State => q k) by fun_prop).contDiffAt.comp _ h
  have b : ContDiffAt ℝ 1 (fun z : Vec × ℝ => Bsq (orbit z.1 z.2)) (d.val,t) :=
    ((a 3).pow 2).add ((a 5).pow 2)
  obtain ⟨_,ha,hr⟩ := sector d t
  have U : ContDiffAt ℝ 1 (fun z : Vec × ℝ => uu (orbit z.1 z.2)) (d.val,t) :=
    (b.log (Bsq_pos ha).ne').neg.div_const 2
  cases i
  · exact ((a 2).log hr.ne').neg
  · exact U
  · exact (((a 5).log ha.ne').neg).sub U

theorem vel_smooth (d : Data) (t : ℝ) (i : Wall) :
    ContDiffAt ℝ 1 (fun z : Vec × ℝ => coord i (vel (orbit z.1 z.2))) (d.val,t) := by
  have h : ContDiff ℝ 1 (fun q : State => coord i (vel q)) := by
    cases i <;> simp only [vel,coord,ray] <;> fun_prop
  exact (h.comp contDiff_orbit_joint).contDiffAt

def Face.equation (a : Face) (z : Vec × ℝ) := a.normal (walls (orbit z.1 z.2))

theorem Face.contDiffAt (a : Face) (d : Data) (t : ℝ) :
    ContDiffAt ℝ 1 a.equation (d.val,t) := by
  cases a with
  | incoming i => exact (log_smooth d t i).neg
  | horizontal =>
    exact (((log_smooth d t .frame1).add
      (contDiffAt_const.mul (log_smooth d t .frame3))).div_const 3).add
      ((log_smooth d t .curvature).div_const 2)

theorem Window.local_time (w : Window d a c L M B) :
    ∃ τ : Vec → ℝ, ContDiffAt ℝ 1 τ d.val ∧ τ d.val = w.time ∧
      ∀ᶠ y in 𝓝 d.val, ∀ e : Data, e.val = y → ∀ v : Window e a c L M B, τ y = v.time := by
  have hp : 0 < a.speed d w.time :=
    pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) (w.speed_lower w.time_mem)) w.inv_pos.le
  obtain ⟨τ,hτ,ht,he,_⟩ := implicit_time (a.contDiffAt d w.time) (a.level_deriv d w.time) hp.ne'
  have hm : ∀ᶠ y in 𝓝 d.val, τ y ∈ Icc 0 M :=
    hτ.continuousAt (by rw [ht]; exact Icc_mem_nhds w.time_open.1 w.time_open.2)
  refine ⟨τ,hτ,ht,?_⟩
  filter_upwards [he,hm] with y hy hm'
  intro e hey v
  subst y
  exact v.unique hm' (hy.trans w.hit)

end Bianchi32.Free
