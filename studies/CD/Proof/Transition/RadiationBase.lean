module
public import Transition.WallExistence
public import Transition.ShearScalar

@[expose] public section
noncomputable section
namespace Transition.Radiation
open Real

/-! Time jets and frequency jets. The rate component is always the
time derivative. The independent variable of a frequency jet is z. -/

variable {a : ℝ → ℝ} {m t₀ κ : ℝ} {j k : ℝ → Shear.Jet}

theorem bracket_const (hj : ∀ t, Wall.JetAt (a t) j t)
    (hk : ∀ t, Wall.JetAt (a t) k t) (s t : ℝ) :
    Shear.bracket (j s) (k s) = Shear.bracket (j t) (k t) := by
  have hd (t : ℝ) := (hj t).wronskian (hk t)
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) s t

theorem ivp (ha : Continuous a) (t₀ : ℝ) (x : Shear.Jet) :
    ∃ j : ℝ → Shear.Jet, j t₀ = x ∧ ∀ t, Wall.JetAt (a t) j t := by
  obtain ⟨b,hb,hj,hk⟩ := Wall.oscillator_pair ha
  have h : (b t₀).valid := (bracket_const hj hk t₀ 0).trans hb
  let c := -Shear.bracket (b t₀).Y x / Shear.wr
  let d := Shear.bracket (b t₀).J x / Shear.wr
  exact ⟨fun t => (b t).eval c d,Shear.Pair.recover h x,
    fun t => (hj t).combine (hk t) c d⟩

theorem oscillator (m t₀ : ℝ) (x : Shear.Jet) :
    ∃ j : ℝ → Shear.Jet, j t₀ = x ∧ ∀ t, Wall.JetAt (m^2 - exp (-t)^2) j t :=
  ivp (a := fun t => m^2 - exp (-t)^2) (by fun_prop) t₀ x

def freq (j : ℝ → Shear.Jet) (z : ℝ) := j (-log z)

theorem freq_exp (j : ℝ → Shear.Jet) (t : ℝ) : freq j (exp (-t)) = j t := by
  simp [freq]

theorem freq_shift (j : ℝ → Shear.Jet) (hk : 0 < κ) (t : ℝ) :
    freq j (Wall.waveNumber κ t) = j (t - log κ) := by
  rw [freq,Wall.waveNumber,log_mul hk.ne' (exp_pos _).ne',log_exp]
  congr 1
  ring

end Transition.Radiation
