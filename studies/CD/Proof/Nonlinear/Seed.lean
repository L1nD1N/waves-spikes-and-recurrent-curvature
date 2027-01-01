module

public import Nonlinear.SeedJet

/-! Actual solutions in the areal chart of every interior VI orbit.
The curves defining the two coordinate jets are mapped back through the
inverse clock. The nonlinear family is defined for all real parameters
throughout the same open strip. -/

@[expose] public section
noncomputable section

namespace Nonlinear

open Transition.Tilt Ehlers

variable (x : Bianchi32.Data)

/-- Full directional derivative for curves in the (s,θ) chart. -/
theorem seed_chartJet (t α β : ℝ) {s θ : ℝ → ℝ}
    (h0 : s 0 - θ 0 = seedClock x t)
    (hs : HasDerivAt s α 0) (hθ : HasDerivAt θ (β * (seedBase x t).c) 0) :
    Jet (fun r => seedProfile x (s r, θ r))
      (α * V (seedBase x t).U + β * T (seedBase x t).U)
      ((α - β * (seedBase x t).c) • (seedBase x t).B)
      ((α - β * (seedBase x t).c) * (seedBase x t).M) ∧
    HasDerivAt (fun r => (seedProfile x (s r, θ r)).l)
      ((α - β * (seedBase x t).c) * (seedBase x t).lam) 0 := by
  let τ := fun r => seedTime x (s r - θ r)
  have he : τ 0 = t := by simp [τ, h0]
  have hi := seedTime_deriv x t
  rw [← h0] at hi
  have hτ : HasDerivAt τ ((α - β * (seedBase x t).c) / seedPace x t) 0 := by
    apply (hi.comp 0 (hs.sub hθ)).congr_deriv
    rw [div_eq_mul_inv, mul_comm]
  constructor
  · have j := seed_jet x α β (τ := τ) (θ := θ) (by rw [he]; exact hτ)
      (by rw [he]; exact hθ)
    rw [he] at j
    exact j
  · have hl := seed_l_deriv x t
    rw [← he] at hl
    apply (hl.comp 0 hτ).congr_deriv
    have hp := (seedPace_pos x t).ne'
    rw [he]
    field_simp

/-- The two original positive scalars, without taking logarithms. -/
theorem seed_chart_scalars (t α β : ℝ) {s θ : ℝ → ℝ}
    (h0 : s 0 - θ 0 = seedClock x t)
    (hs : HasDerivAt s α 0) (hθ : HasDerivAt θ (β * (seedBase x t).c) 0) :
    HasDerivAt (fun r => (seedProfile x (s r, θ r)).c)
      ((α - β * (seedBase x t).c) * ((seedBase x t).lam * (seedBase x t).c)) 0 ∧
    HasDerivAt (fun r => (seedProfile x (s r, θ r)).N)
      ((α - β * (seedBase x t).c) * (2 * (seedBase x t).N * (seedBase x t).M)) 0 := by
  obtain ⟨j,hl⟩ := seed_chartJet x t α β h0 hs hθ
  have he : seedProfile x (s 0, θ 0) = seedFields x t (θ 0) := by
    simp [seedProfile, h0]
  constructor
  · apply hl.exp.congr_deriv
    rw [he, ← Fields.c, seedFields_c]
    ring
  · apply (j.dmu.const_mul 2).exp.congr_deriv
    rw [he, ← Fields.N, seedFields_N]
    ring

/-- At fixed ξ the two areal coordinates have Hubble velocities d and a²/d. -/
theorem seedGroupPoint_deriv (t ξ : ℝ) :
    HasDerivAt (fun u => (seedGroupPoint x u ξ).1) (seedVI x t).d t ∧
    HasDerivAt (fun u => (seedGroupPoint x u ξ).2) (seedDrift x t) t := by
  have h := (seedPhase_deriv x t).const_add ξ
  refine ⟨?_, h⟩
  apply ((seedClock_deriv x t).hasDerivAt.add h).congr_deriv
  have hd := (seedInterior x t).d.ne'
  unfold seedPace seedDrift Repeated.pace VI.delta
  field_simp
  ring

theorem seed_time_jet (t θ : ℝ) :
    Jet (timeLine (seedProfile x) (seedPoint x t θ))
      (V (seedBase x t).U) (seedBase x t).B (seedBase x t).M ∧
    HasDerivAt (fun r => (timeLine (seedProfile x) (seedPoint x t θ) r).l)
      (seedBase x t).lam 0 := by
  have h := seed_chartJet x t 1 0 (s := fun r => seedClock x t + θ + r)
    (θ := fun _ => θ) (by simp) ((hasDerivAt_id' 0).const_add _)
    (by simpa using hasDerivAt_const (0 : ℝ) θ)
  unfold timeLine
  simpa [seedPoint] using h

theorem seed_space_jet (t θ : ℝ) :
    Jet (spaceLine (seedProfile x) (seedPoint x t θ))
      (T (seedBase x t).U) ((-(seedBase x t).c) • (seedBase x t).B)
      (-((seedBase x t).c * (seedBase x t).M)) := by
  have h := seed_chartJet x t 0 1 (s := fun _ => seedClock x t + θ)
    (θ := fun r => θ + (seedBase x t).c * r) (by simp) (hasDerivAt_const 0 _)
    (by simpa using (((hasDerivAt_id' 0).const_mul (seedBase x t).c).const_add θ))
  unfold spaceLine
  rw [seedProfile_point, seedFields_c]
  simpa [seedPoint] using h.1

theorem seed_solution (t θ : ℝ) :
    SolutionAt (seedProfile x) (seedPoint x t θ) := by
  unfold SolutionAt
  dsimp only
  rw [seedProfile_point, seedFields_N, seedFields_U, seedFields_M, seedFields_flux]
  exact ⟨seedFields_pos x t θ, (seed_time_jet x t θ).2, _, _,
    (seed_time_jet x t θ).1, seed_space_jet x t θ, seedBase_wave x t⟩

theorem seed_transfer (ε t θ : ℝ) :
    SolutionAt (fun p => transfer ε (seedProfile x p)) (seedPoint x t θ) :=
  covariance ε (seed_solution x t θ)

theorem seed_transfer_strip (ε : ℝ) {p : Domain} (hp : p ∈ seedStrip x) :
    SolutionAt (fun q => transfer ε (seedProfile x q)) p := by
  obtain ⟨t, θ, rfl⟩ := seedStrip_param x hp
  exact seed_transfer x ε t θ

theorem seed_transfer_group (ε t ξ : ℝ) :
    SolutionAt (fun p => transfer ε (seedProfile x p)) (seedGroupPoint x t ξ) :=
  seed_transfer x ε t (ξ + seedPhase x t)

end Nonlinear
