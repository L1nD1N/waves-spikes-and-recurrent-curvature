module
public import Repeated.Instability
public import Repeated.PointEstimate

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiZero BianchiAttractor Filter MeasureTheory Set

/-! The value of one real wave at one prescribed event on each cut.
The sampling positions are fixed before discarding a null set of inputs. -/

/-- The four real variations at the background event with tilted coordinate u.
The matched values of (s,Q) are those of this event on this return. -/
def realPair (x : Data) (k : ℝ) (m : ℝ → Mode ℂ) (t u : ℝ) : RWave :=
  fun i => realSignal k (pairReadout (state x t) (freq k) (m t) i) u

/-- Include the translation of the spatial origin and the sampling phase. -/
def eventMatrix (x : Data) (k s t u : ℝ) : Mat :=
  (Complex.exp (freq k*u) * unphase x k s t) • relMeasured x k s t

theorem event_det (x : Data) (k s t u : ℝ) :
    ‖(eventMatrix x k s t u).det‖ = ‖(relMeasured x k s t).det‖ := by
  rw [eventMatrix, Matrix.det_smul, norm_mul, norm_pow, norm_mul, unphase_norm]
  simp [Complex.norm_exp, freq]

variable {x : Data} {k s t : ℝ} {T : ℕ → ℝ} {q : State} {v : Wave} {m : ℝ → Mode ℂ}

theorem Physical.event (hm : Physical x k s v m) (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : (bg (orbit x t)).U 3 ≠ 0) (u : ℝ) :
    realPair x k m t u = point (eventMatrix x k s t u) v := by
  funext i
  rw [realPair, hm.pair hx hk ht, realSignal, point, eventMatrix, Matrix.smul_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

theorem Returns.at_events (r : Returns x T q) (hk : k ≠ 0) (s : ℝ) (u : ℕ → ℝ) :
    ∀ᵐ v : Wave ∂volume, ∀ m : ℝ → Mode ℂ, Physical x k s v m →
      PointGrows T (fun j => ‖realPair x k m (T j) (u j)‖) := by
  have he : Expands x T (fun j => eventMatrix x k s (T j) (u j)) := by
    obtain ⟨c,hc,h⟩ := r.relational hk s
    refine ⟨c,hc,?_⟩
    filter_upwards [h] with j hj
    rw [event_det]
    exact hj
  filter_upwards [he.real_point r] with v hv
  intro m hm
  obtain ⟨hl,c,hc,h⟩ := hv
  refine ⟨hl.congr' ?_,c,hc,fun p hp => ?_⟩
  · filter_upwards [r.regular] with j hj
    rw [hm.event r.positive hk hj.2]
  · filter_upwards [r.regular,h p hp] with j hj hb
    rw [hm.event r.positive hk hj.2]
    exact hb

/-- The same solution works for complex profiles, a real pair measurement
at a prescribed point on each cut, and the augmented quotient state. -/
theorem pointwise_instability :
    ∀ᵐ x ∂volume, x ∈ luData →
      IntegrableOn (fun t => orbit x t 5) (Ici (0:ℝ)) volume ∧
      ∃ T q, Returns x T q ∧
        (∀ᶠ j in atTop, Good (orbit x (T j)) ∧ (bg (orbit x (T j))).U 3 ≠ 0) ∧
        ∀ k : ℝ, k ≠ 0 → ∀ s : ℝ, ∀ u : ℕ → ℝ, ∀ᵐ v : Wave ∂volume,
          ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧ Signals x k T m ∧
            Grows T (fun j => ‖(state x (T j)).augment (freq k) (m (T j))‖) ∧
            PointGrows T (fun j => ‖realPair x k m (T j) (u j)‖) := by
  filter_upwards [repeated_instability] with x hx hd
  obtain ⟨hi,T,q,r,hr,h⟩ := hx hd
  refine ⟨hi,T,q,r,hr,?_⟩
  intro k hk s u
  filter_upwards [h k hk s,r.at_events hk s u] with v hv hu
  obtain ⟨m,hm,ho,ha⟩ := hv
  exact ⟨m,hm,ho,ha,hu m hm⟩

end Repeated
