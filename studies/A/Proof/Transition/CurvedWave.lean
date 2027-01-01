module
public import Transition.CurvedWaveEntry

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Wall Set Filter
open scoped Real Topology


/-! Transport of the matched incoming mode at any prescribed point of the
fixed time interval. The comparison uses a single reference propagator
for all trials once their frequencies agree. -/

variable {m L κ t : ℝ} {x : ℕ → Trial} {l : Filter ℕ}

theorem fixed_transfer_limit (h : ∀ᶠ i in l, Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) l (𝓝 0)) (hκ : ∀ᶠ i in l, (x i).k = κ)
    {Q : ℝ → Uniform.Op}
    (hQ : IsTransfer (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ) Q (-L) L)
    (ht : t ∈ Icc (-L) L) :
    Tendsto (fun i => (x i).P t) l (𝓝 (Q t)) := by
  obtain ⟨C,_,hb⟩ := Clock.transfer m
  have he := tendsto_clock_error m L hη
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hu := ((he.const_mul C).mul_const (t+L)).mul_const (Real.exp (C*(t+L)))
  simp only [mul_zero,zero_mul] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
  filter_upwards [h,hκ] with i hi hiκ
  have ha := hi.actual
  have hk := hi.pos.ne'
  rw [hiκ] at ha hk
  exact hb hi.near hi.bound hk ha hQ t ht

theorem matched_entry_limit (hL : 0 ≤ L) (h : ∀ᶠ i in l, Fits (3/2) L (x i))
    (hη : Tendsto (fun i => (x i).η) l (𝓝 0)) :
    Tendsto (fun i => point (cut L (x i) (-L))) l (𝓝 (point (ref (3/2) (-L)))) :=
  tendsto_point_matched (A := fun i => (x i).A) (R := fun i => (x i).R)
    (h.mono fun _ hi => hi.near) hη (left_mem_Icc.mpr (neg_le_self hL))

theorem eventually_initial (hL : 0 ≤ L) (κ : ℝ) (h : ∀ᶠ i in l, Fits (3/2) L (x i))
    (hη : Tendsto (fun i => (x i).η) l (𝓝 0)) :
    ∀ᶠ i in l, let a := cut L (x i) (-L)
               let v := Uniform.pack.symm (initial L κ a)
               a.toComplex.Admissible (freq κ) v ∧ a.toComplex.coords v = canonical κ (-L) := by
  filter_upwards [eventually_pivots_of_tendsto (a := fun i => cut L (x i) (-L))
    (by norm_num) (matched_entry_limit hL h hη)] with i hi
  exact ⟨initial_admissible L κ _ hi.2,initial_coords L κ _ hi.1⟩

theorem wave_limit (hL : 0 ≤ L) (hk : 0 < κ)
    (h : ∀ᶠ i in l, Fits (3/2) L (x i))
    (hη : Tendsto (fun i => (x i).η) l (𝓝 0))
    (hκ : ∀ᶠ i in l, (x i).k = κ) (ht : t ∈ Icc (-L) L) :
    Tendsto (fun i => (x i).P t (initial L κ (cut L (x i) (-L)))) l
      (𝓝 (modelWave (3/2) κ (Wave.data κ) t)) := by
  obtain ⟨Q,hQ⟩ := exists_transfer (neg_le_self hL)
    (Uniform.model_continuous (3/2) κ (Icc (-L) L))
  have hp := fixed_transfer_limit h hη hκ hQ ht
  have hi := initial_limit (a := fun i => cut L (x i) (-L)) hk (matched_entry_limit hL h hη)
  have hv := apply_limit hp hi
  rwa [modelWave_transfer hk hQ (Weyl.data_solves hk) ht] at hv

end Transition.Curved
