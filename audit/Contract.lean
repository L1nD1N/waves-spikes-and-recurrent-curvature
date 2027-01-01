import Common

open Common Nonlinear BianchiZero BianchiPast BianchiAttractor Filter MeasureTheory
open scoped Topology

#print Common.AtCenter
#print Common.Passages
#print Common.Readings
#print Common.OppositeLimits
#check Common.exact_layer
#check Common.finite_time
#check Common.common_returns

/-! Extract a usable consequence of the joint statement. The twist and the real deformation parameter are fixed.
The initial Hubble normalization varies continuously with the seed. -/
example : ∀ᵐ z ∂volume, z ∈ luData → ∀ ε ξ κ : ℝ, κ ≠ 0 →
    ∃ (x : Bianchi32.Data) (y : ℕ → Bianchi32.Data) (T : ℕ → ℝ) (q : State),
      x.val = z ∧ Passages x T q ∧ Readings x T ∧
      SmoothApproach y (fun _ => ε) x ε ∧
      (∀ j, Tendsto (fun n => K (y n) ε (fixedScale κ (y n)) (T j) ξ) atTop (𝓝 (K x ε (fixedScale κ x) (T j) ξ))) ∧
      Tendsto (fun j => K x ε (fixedScale κ x) (T j) ξ) atTop atBot ∧
      (∀ n, Tendsto (fun j => K (y n) ε (fixedScale κ (y n)) (T j) ξ) atTop atTop) := by
  filter_upwards [common_returns] with z hz hd ε ξ κ hk
  obtain ⟨x,hx,_,T,_,q,_,_,hp,hw,_,_,_,y,ho,hy,_,hs⟩ := hz hd
  refine ⟨x,y,T,q,hx,hp,hw,(hs ε (fun _ => ε) tendsto_const_nhds).1,?_⟩
  exact ho ε (fun _ => ε) tendsto_const_nhds (fixedScale κ x) _
    (fixedScale_limit hy hk) ξ (fun _ => ξ)
    (Eventually.of_forall fun _ => le_rfl)
