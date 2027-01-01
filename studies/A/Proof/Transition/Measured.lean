module
public import Transition.Wave

@[expose] public section
noncomputable section
namespace Transition.Wave
open Wall Complex Readout Filter Real
open scoped Topology

/-- The measured complex amplitude of the intrinsic derivative at the
clock-matched crest, applied to arbitrary real seed data. -/
def measure (m κ : ℝ) (x : Quad) : ℂ :=
  let v := liftWall m 0 1 κ x
  observed (bg m 0 1) (I*κ) v.1 v.2.1 v.2.2

theorem clock_crest (m : ℝ) :
    chiRate (bg m 0 1) = 2+(m:ℂ)^2/2 := by
  simp [chi_rate_eq,bg,Tilt.dot]
  ring

theorem energy_crest (m : ℝ) :
    phiRate (bg m 0 1) = -(m:ℂ)^2 := by
  simp [phiRate,phiFirst,bg,Tilt.dot,Tilt.Base.B,Tilt.unmix,Tilt.mix,
    Tilt.Base.e,Tilt.F]

theorem measure_crest {κ : ℝ} (hκ : κ ≠ 0) (m : ℝ) (x : Quad) :
    measure m κ x =
      -I * (κ * (x 3 + m*(x 0-x 1)+m^2*(x 2-m*x 0)/(2+m^2/2)) : ℝ) := by
  have hn : (κ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hκ
  have hp : (2:ℂ)+(m:ℂ)^2/2 ≠ 0 := by
    exact_mod_cast (show (2:ℝ)+m^2/2 ≠ 0 by positivity)
  simp only [measure,observed,energy_crest,clock_crest]
  simp [phiFirst,chiFirst,liftWall,embed,bg,Tilt.Base.e,Tilt.dot,toWall_eq,beta,numerator,
    mul_div_cancel₀ _ hn]
  field_simp
  ring

theorem measure_transverse {κ : ℝ} (hκ : κ ≠ 0) (m v v' : ℝ) :
    measure m κ ![0,0,v,v'] = -I * Crest.readout m κ v v' := by
  rw [measure_crest hκ]
  simp [Crest.readout]

def transverse (m : ℝ) (V Vd : ℝ → ℝ) (κ : ℝ) :=
  -(measure m κ ![0,0,V κ,Vd κ]).im

/-- Two explicit modes. The sine amplitudes have different powers of κ. -/
theorem crest_limits :
    Tendsto (fun κ => √κ * transverse (3/2) Crest.V Crest.Vdot κ)
      (𝓝[>] 0) (𝓝 (111/50)) ∧
    Tendsto (transverse (3/2) Crest.V Crest.Vdot) (𝓝[>] 0) atTop ∧
    Tendsto (fun κ => transverse (1/2) Crest.Half.V Crest.Half.Vdot κ / √κ)
      (𝓝[>] 0) (𝓝 (21/34)) := by
  refine ⟨Crest.scaled_limit.congr' ?_, Crest.divergence.congr' ?_,
    Crest.Half.scaled_limit.congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with κ h
    change 0 < κ at h
    simp [Crest.crest, Crest.Half.crest, transverse, measure_transverse h.ne']

def seed (κ t : ℝ) : Quad :=
  ![0,0,Crest.V (waveNumber κ t),Crest.Vdot (waveNumber κ t)]

def state (κ t : ℝ) :=
  liftWall (3/2) (taubT (3/2) t) (taubS (3/2) t) (waveNumber κ t) (seed κ t)

def data (κ t : ℝ) :=
  toWall (3/2) (taubT (3/2) t) (taubS (3/2) t) (waveNumber κ t) (seed κ t)

def signal (κ : ℝ) :=
  -(observed (bg (3/2) 0 1) (I*κ)
    (state κ 0).1 (state κ 0).2.1 (state κ 0).2.2).im

theorem seed_solves {κ : ℝ} (hκ : 0 < κ) (t : ℝ) :
    SeedAt (3/2) (waveNumber κ) (seed κ) t := by
  obtain ⟨hv, hv'⟩ := Crest.oscillator hκ t
  exact seed_of_deriv (U := fun _ => 0) (U' := fun _ => 0) (hasDerivAt_const _ _)
    (by simpa using hasDerivAt_const t (0:ℝ)) hv hv'

theorem signal_eq (κ : ℝ) : signal κ = transverse (3/2) Crest.V Crest.Vdot κ := by
  simp [signal,state,taubS,taubT,waveNumber,seed,transverse,measure]

/-- A single constrained family. The data are measured at z=1 and the
output at t=0. Both slices are specified in the same profile. -/
theorem one_pass :
    (∀ κ : ℝ, 0 < κ →
      (1/2 ≤ ‖data κ (log κ)‖ ∧ ‖data κ (log κ)‖ ≤ 7) ∧
      ∀ t : ℝ, let a := bg (3/2) (taubT (3/2) t) (taubS (3/2) t)
               let ω := I*waveNumber κ t
               a.lin ω (state κ t) = 0 ∧
               HasDerivAt (state κ) (a.rhs ω (state κ t)) t) ∧
    Tendsto (fun κ => √κ * signal κ) (𝓝[>] 0) (𝓝 (111/50)) ∧
    Tendsto signal (𝓝[>] 0) atTop := by
  refine ⟨?_, ?_, ?_⟩
  · intro κ hκ
    constructor
    · have hfreq : waveNumber κ (log κ) = 1 := Crest.frequency_log hκ
      unfold data seed
      rw [hfreq]
      exact Crest.incoming_bounds (taub_unit _ _)
    · intro t
      exact ⟨momentum _ _ _ _ _ (taub_unit _ _),
        lift_deriv (taub_profile _ hκ.ne' t) (seed_solves hκ t)⟩
  · simpa only [signal_eq] using crest_limits.1
  · rw [show signal = _ from funext signal_eq]
    exact crest_limits.2.1

end Transition.Wave
