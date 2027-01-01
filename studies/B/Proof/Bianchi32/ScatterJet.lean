module
public import Bianchi32.ScatterJetBounds
public import Bianchi32.FreeJetBase

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real

/-! Jets of genuine single-wall passages.
The same elapsed time is used for the entire incident family. -/

variable {f : ℝ → Data} {x A : ℝ} {i : Wall}

theorem scatter_budget (p : Plan) (hf : Smooth f x)
    (hut : Free.Above (p.w/2) (jet f x).Y) (hA : 0 < A) (ha : |(jet f x).a| ≤ A)
    (hU : limW (jet f x).U (p.x^50 * p.T * A)) :
    Scatter.budget p.w (Free.initialNorm f x) (Scatter.dirNorm f x) ≤ 101*A := by
  have hn := jet_initial p hf hut hA ha hU
  have hv := jet_velocity p hf hut hA ha hU
  have hd : Scatter.dirNorm f x ≤ 100*A := by
    simp only [Scatter.dirNorm,Free.supWall,max_le_iff]
    exact ⟨hv _,hv _,hv _⟩
  unfold Scatter.budget
  linarith only [hd,mul_le_mul_of_nonneg_left hn (Free.tiny_pos p.w).le,
    mul_le_mul_of_nonneg_right p.scatter_discount hA.le]

theorem scatter_vec (p : Plan)
    (h : ∀ᶠ y in 𝓝 x, Scatter.Window (f y) i p.w (p.scale.A/2) p.scale.D p.scale.B)
    (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y)
    (hA : 0 < A) (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50 * p.T * A))
    (j : Wall) :
    |coord j (jet (shift f (fun _ => p.scale.D)) x).U -
      coord j ((jet f x).bounce i).U| ≤ p.w^400 * A := by
  have hu (k : Wall) : HasDerivAt (Free.position f 0 k) (coord k (jet f x).U) x := by
    rw [jet_pos]
    exact ((Free.position_smooth hf (τ := 0) contDiffAt_const k).differentiableAt
      one_ne_zero).hasDerivAt
  have hr := Scatter.reflected_deriv (P := fun y => walls (Scatter.pt (f y) 0)) hu i j
  have hp := ((Free.position_smooth hf (τ := fun _ => p.scale.D) contDiffAt_const j).differentiableAt
    one_ne_zero).hasDerivAt
  have he := hp.sub hr
  rw [shift_U]
  change |deriv _ _ - coord j (reflect i (jet f x).U)| ≤ _
  rw [← he.deriv]
  refine (Scatter.Family.position_deriv h hf j).trans ?_
  have hb := scatter_budget p hf hut hA ha hU
  refine (mul_le_mul_of_nonneg_left hb h.self_of_nhds.toScale.position_pos.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.scatter_position hA.le

theorem scatter_jet (p : Plan)
    (h : ∀ᶠ y in 𝓝 x, Scatter.Window (f y) i p.w (p.scale.A/2) p.scale.D p.scale.B)
    (hf : Smooth f x) (hA : 0 < A)
    (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50 * p.T * A)) :
    Smooth (shift f (fun _ => p.scale.D)) x ∧
    Approx p A (jet (shift f (fun _ => p.scale.D)) x) ((jet f x).bounce i) := by
  have w := h.self_of_nhds
  have hut : Free.Above (p.w/2) (jet f x).Y :=
    fun j => (show p.w/2 ≤ p.w by linarith only [p.w0]).trans (w.above_in j)
  refine ⟨Scatter.Family.flow_smooth hf p.scale.D,fun j => ?_,fun j => ?_,
    scatter_vec p h hf hut hA ha hU,fun j => ?_⟩
  · rw [shift_Y]
    exact (w.map_estimates.2.2.2 j).2.1.trans p.scatter_time
  · simp only [jet,shift,run_advance,add_zero,Jet.bounce]
    exact (w.unit_direction p.scatter_cut j).trans p.scatter_dir
  · refine (Scatter.Family.unit_first_variation h hf p.scatter_cut j).trans ?_
    have hn := jet_initial p hf hut hA ha hU
    refine (mul_le_mul_of_nonneg_left hn p.scatter_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right p.scatter_ang hA.le

end Bianchi32.Quant
