module
public import Transition.PassageTrial
public import Transition.PassageEnter
public import Transition.PassageLeave
public import Transition.PassageShift
public import Transition.PassageTable
public import Transition.PassageModel

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Filter Set
open scoped Matrix Real Topology

/-! Continuity after balancing. On the high branch the two dependent
coordinates are reconstructed. On the low branch they are propagated.
No division by the limiting frequency is made on the low branch. -/

variable {m L : ℝ} {b : ℝ → Frame} {x : ℕ → Trial} {f : Ultrafilter ℕ}

theorem send_difference (hm : 0 < m) (hL : 0 ≤ L)
    (h : ∀ᶠ i in (f : Filter ℕ), Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) (f : Filter ℕ) (𝓝 0))
    {w : ℕ → ℝ} {a d : ℕ → Frame} {hi : Bool} {ξ τ : ℝ} {I O : Table}
    (hh : hi = true → ξ = 1)
    (he : ∀ᶠ i in (f : Filter ℕ),
      (hi = true → 1 ≤ (x i).k) ∧ (hi = false → (x i).k ≤ 1))
    (hξ : Tendsto (fun i => unitFreq (x i).k) (f : Filter ℕ) (𝓝 ξ))
    (hτ : Tendsto (fun i => small (x i).k) (f : Filter ℕ) (𝓝 τ))
    (hi' : Tendsto (fun i => table (zoom (x i).k) (w i) (a i)) (f : Filter ℕ) (𝓝 I))
    (ho' : Tendsto (fun i => table (zoom (x i).k) (w i) (d i)) (f : Filter ℕ) (𝓝 O))
    (u : Coeff) :
    Tendsto (fun i => (w i)^2 •
      (send hi m (x i).k (cut L (x i) (-L)) (cut L (x i) L) (a i) (d i) ((x i).P L) u -
       send hi m (x i).k (ref m (-L)) (ref m L) (a i) (d i) ((x i).Q L) u))
      (f : Filter ℕ) (𝓝 0) := by
  obtain ⟨U,hQ⟩ := exists_model_limit (l := f) (m := m) (κ := fun i => (x i).k)
    (Q := fun i => (x i).Q) hL (h.mono fun _ H => H.model)
  have hP := tending_operators h hη hQ
  have hc : ∀ᶠ i in (f : Filter ℕ), Clock.Close m m L (x i).η (x i).A (x i).R :=
    h.mono fun _ H => H.near
  have ha := tendsto_point_matched hc hη (left_mem_Icc.mpr (neg_le_self hL))
  have hd := tendsto_point_matched hc hη (right_mem_Icc.mpr (neg_le_self hL))
  have hp := tendsto_outlet hm hh hξ hτ hd ho'
    (apply_limit hP (tendsto_inlet hm hξ hτ ha hi' u))
  have hq := tendsto_outlet hm hh hξ hτ (t := L) tendsto_const_nhds ho'
    (apply_limit hQ (tendsto_inlet hm hξ hτ (t := -L) tendsto_const_nhds hi' u))
  have hz := hp.sub hq
  rw [sub_self] at hz
  refine hz.congr' ?_
  filter_upwards [h,he] with i H H'
  simp only [inlet_eq,ContinuousLinearMap.map_smul_of_tower,outlet_eq H.pos H'.1 H'.2,
    smul_sub,send,cut]

def weightedDiff (m L : ℝ) (b : ℝ → Frame) (x : Trial) (u : Coeff) : Vec ℂ :=
  (weight m x.k)^2 •
    (transfer m x.k L b (cut L x (-L)) (cut L x L) (x.P L) u -
      colored (Shear.scattering m x.k 0 b L L *ᵥ u))

def scaledDiff (m L : ℝ) (b : ℝ → Frame) (x : Trial) (u : Coeff) : Vec ℂ :=
  scaledTransfer m x.k L b (cut L x (-L)) (cut L x L) (x.P L) u -
    colored (Joint.scaledAt m b x.k L *ᵥ u)

theorem weighted_limit (hb : Joint.Basis m b) (hL : 0 ≤ L)
    (h : ∀ᶠ i in (f : Filter ℕ), Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) (f : Filter ℕ) (𝓝 0)) (u : Coeff) :
    Tendsto (fun i => weightedDiff m L b (x i) u) (f : Filter ℕ) (𝓝 0) := by
  let k := fun n => (x n).k
  have hk : ∀ᶠ i in (f : Filter ℕ), 0 < k i := h.mono fun _ H => H.pos
  obtain ⟨hi,ξ,τ,hh,he,hξ,hτ⟩ := split_freq hk
  obtain ⟨I,hI⟩ := profile_limit hb L k f hk
  obtain ⟨O,hO⟩ := profile_limit hb (-L) k f hk
  have ht := send_difference hb.pos hL h hη (w := fun n => weight m (k n))
    (a := fun n => b (zin (k n) L)) (d := fun n => b (zout (k n) L))
    hh (he.mono fun _ H => frequency_bounds H) hξ hτ hI hO u
  refine ht.congr' ?_
  filter_upwards [h,he] with i H H'
  rw [weightedDiff,transfer,show high (x i).k = hi from H',send_model hb hL H.pos H.model]

theorem scaled_limit (hb : Joint.Basis m b) (hL : 0 ≤ L)
    (h : ∀ᶠ i in (f : Filter ℕ), Fits m L (x i))
    (hη : Tendsto (fun i => (x i).η) (f : Filter ℕ) (𝓝 0))
    (hs : ∀ᶠ i in (f : Filter ℕ), (x i).k ≤ 1) (u : Coeff) :
    Tendsto (fun i => scaledDiff m L b (x i) u) (f : Filter ℕ) (𝓝 0) := by
  let k := fun n => (x n).k
  have hk : ∀ᶠ i in (f : Filter ℕ), 0 < k i := h.mono fun _ H => H.pos
  obtain ⟨_,ξ,τ,_,_,hξ,hτ⟩ := split_freq hk
  have hz : ∀ᶠ i in (f : Filter ℕ), zoom (k i) = 1 :=
    hs.mono fun i H => by simp [k,zoom,max_eq_left H]
  have hi (t : ℝ) : ∃ T : Table, Tendsto (fun i => table (zoom (k i)) 1
      (change m (k i) L b (zin (k i) t))) (f : Filter ℕ) (𝓝 T) := by
    obtain ⟨T,ht⟩ := normalized_limit hb L t k f hk hs
    refine ⟨T,ht.congr' ?_⟩
    filter_upwards [hz] with i H
    rw [H]
    rfl
  obtain ⟨I,hI⟩ := hi L
  obtain ⟨O,hO⟩ := hi (-L)
  have ht := send_difference hb.pos hL h hη (w := fun _ => 1) (hi := false)
    (a := fun n => change m (k n) L b (zin (k n) L))
    (d := fun n => change m (k n) L b (zout (k n) L))
    (by simp) (hs.mono fun _ H => ⟨by simp,fun _ => H⟩) hξ hτ hI hO u
  refine ht.congr' ?_
  filter_upwards [h] with i H
  rw [one_pow,one_smul,scaledDiff,← scaledTransfer_ref hb H.pos L _
    (send_model hb hL H.pos H.model false)]
  rfl

end Transition.Passage
