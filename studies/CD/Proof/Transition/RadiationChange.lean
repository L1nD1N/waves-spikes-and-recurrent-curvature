module
public import Transition.RadiationBase

@[expose] public section
noncomputable section
namespace Transition.Radiation
open Real

/-! Translation between time jets at z = exp(−t) and functions of z.
Changing the frequency scale translates the time variable and leaves
the rate convention unchanged. -/

variable {a : ℝ → ℝ} {j f : ℝ → Shear.Jet} {κ z t m : ℝ}

/-- The first-order scalar system in the independent variable z.
The second component of f is −z times the argument derivative. -/
def JetAtZ (a : ℝ) (f : ℝ → Shear.Jet) (z : ℝ) : Prop :=
  HasDerivAt (fun u => (f u).val) (-(f z).rate / z) z ∧
  HasDerivAt (fun u => (f u).rate) (-a * (f z).val / z) z

theorem freq_deriv (hj : ∀ t, Wall.JetAt (a (exp (-t))) j t) (hz : 0 < z) :
    JetAtZ (a z) (freq j) z := by
  have hd := (hasDerivAt_log hz.ne').neg
  have h := hj (-log z)
  rw [neg_neg,exp_log hz] at h
  constructor
  · convert! h.1.comp z hd using 1
    simp only [freq,div_eq_mul_inv]
    ring
  · convert! h.2.comp z hd using 1
    simp only [freq,div_eq_mul_inv]
    ring

theorem time_deriv (hf : ∀ z, 0 < z → JetAtZ (a z) f z) (hk : 0 < κ) (t : ℝ) :
    Wall.JetAt (a (Wall.waveNumber κ t)) (fun s => f (Wall.waveNumber κ s)) t := by
  have hz := Wall.waveNumber_pos hk t
  have hd := (Wall.taub_profile 0 hk.ne' t).dz
  have h := hf _ hz
  constructor
  · convert! h.1.comp t hd using 1
    field_simp
  · convert! h.2.comp t hd using 1
    field_simp

theorem freq_time (hj : ∀ t, Wall.JetAt (a (exp (-t))) j t) (hk : 0 < κ) (t : ℝ) :
    Wall.JetAt (a (Wall.waveNumber κ t)) (fun s => freq j (Wall.waveNumber κ s)) t :=
  time_deriv (fun _ hz => freq_deriv hj hz) hk t

/-- All four jets get the same time translation. -/
def freqFrame (b : ℝ → Shear.Frame) (z : ℝ) : Shear.Frame := b (-log z)

theorem frame {b : ℝ → Shear.Frame} (hk : 0 < κ)
    (hb : ∀ t, Wall.FrameAt m (fun s => exp (-s)) b t) (t : ℝ) :
    Wall.FrameAt m (Wall.waveNumber κ) (fun s => freqFrame b (Wall.waveNumber κ s)) t :=
  ⟨freq_time (a := fun z => -z^2) (fun u => (hb u).zeroJ) hk t,
   freq_time (a := fun z => -z^2) (fun u => (hb u).zeroY) hk t,
   freq_time (a := fun z => m^2-z^2) (fun u => (hb u).transJ) hk t,
   freq_time (a := fun z => m^2-z^2) (fun u => (hb u).transY) hk t⟩

end Transition.Radiation
