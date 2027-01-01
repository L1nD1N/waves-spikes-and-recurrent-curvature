import Repeated

open Repeated Transition.Tilt BianchiZero BianchiPast BianchiAttractor Filter MeasureTheory Set

/-! Outside the proof library, unfold the interfaces and extract a consequence
in which the orbit, crossing sequence and incident perturbation are explicit. -/
#print Repeated.Returns
#print Repeated.Physical
#print Repeated.Signals
#print Repeated.Grows
#print Repeated.PointGrows
#print Repeated.realPair
#check Repeated.pointwise_instability
#print Repeated.Good
#print Repeated.pairReadout
#print Repeated.fixedReadout
#print Repeated.decoded
#check Repeated.repeated_instability
#check Repeated.Returns.one_channel
#check Repeated.horizon_decay
#check Repeated.two_passages
#check Repeated.finite_passages
#check Repeated.partition_chi
#check Repeated.partition_pair

example : ∀ᵐ x ∂volume, x ∈ luData →
    ∃ T : ℕ → ℝ, StrictMono T ∧ Tendsto T atTop atTop ∧
      (∀ j, orbit x (T j) 0 = -1 ∧ 0 < field (orbit x (T j)) 0) ∧
      ∀ k : ℝ, k ≠ 0 → ∀ s : ℝ, ∀ y : ℕ → ℝ, ∀ᵐ v : Wave ∂volume,
        ∃ m : ℝ → Mode ℂ, Physical x k s v m ∧
          Tendsto (fun j => ‖realPair x k m (T j) (y j)‖) atTop atTop ∧
          Tendsto (fun j => ‖pairReadout (state x (T j)) (freq k) (m (T j))‖) atTop atTop ∧
          ∀ u : ℕ → ℝ, Tendsto (fun j => ‖decoded x k m (T j) 0 (u j)‖) atTop atTop := by
  filter_upwards [pointwise_instability] with x hx hd
  obtain ⟨_,T,_,r,_,h⟩ := hx hd
  refine ⟨T, r.ordered, r.late, fun j => ⟨r.cut j, r.transverse j⟩, ?_⟩
  intro k hk s y
  filter_upwards [h k hk s y] with v hv
  obtain ⟨m,hm,ho,_,he⟩ := hv
  exact ⟨m,hm,he.1,ho.2.1,fun u => (ho.1 (fun _ => 0) u).1⟩

example {x : Repeated.Data} {k l s t : ℝ}
    (hx : x ∈ positiveData) (hk : k ≠ 0) (hl : l ≠ 0)
    (hs : (bg (orbit x s)).U 3 ≠ 0) (ht : (bg (orbit x t)).U 3 ≠ 0) :
    (relTransfer x k s t).det = (relTransfer x l s t).det := by
  rw [relTransfer_volume hx hk hs ht, relTransfer_volume hx hl hs ht]
