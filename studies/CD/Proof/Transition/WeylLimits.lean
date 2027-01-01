module
public import Transition.WeylMode
public import Transition.WeylContinuous
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl
open Real Filter
open scoped Topology

/-! # Exact raw gain for symmetric cuts

Use u = exp(-L/2) for the observation times ±L, with κ = u²/2. All
singular denominators in the oscillator are removed before taking limits.
-/

theorem regular_continuous (s : Degree) {T S z r : ℝ → ℝ} {x : ℝ}
    (ht : ContinuousAt T x) (hs : ContinuousAt S x)
    (hz : ContinuousAt z x) (hr : ContinuousAt r x)
    (hu : S x = 0) (h₁ : speed (3/2) (T x) - 1 ≠ 0)
    (h₂ : speed (3/2) (T x) + 1 ≠ 0) :
    ContinuousAt (fun t => regular s (T t) (S t) (z t) (r t)) x := by
  dsimp only [regular]
  apply continuousAt_contrast
  · unfold speed
    fun_prop
  · fun_prop
  · exact ht
  · unfold velocity psi omega
    fun_prop
  · unfold psi
    fun_prop
  · unfold longitudinal psi
    fun_prop
  · unfold psi
    fun_prop
  · unfold longitudinal psi
    fun_prop
  · simpa [hu] using F_pos h₁ h₂
  · simpa [hu,clockRate_zero] using (base_pos (speed (3/2) (T x))).ne'

def cutT (u : ℝ) := (1-u^6)/(1+u^6)
def cutS (u : ℝ) := 2*u^3/(1+u^6)
def normFactor (u : ℝ) := 1/(u^3 * (1/2 * √(1/2)))
def cutZ (u : ℝ) := u^4/2
def incomingR (u : ℝ) := (1+u^6)/8
def outgoingR (u : ℝ) := u^2*(1+u^6)/8

def entry (s : Degree) (u : ℝ) := transverse s (-cutT u) (cutS u) (1/2)
def exit (s : Degree) (u : ℝ) := transverse s (cutT u) (cutS u) (cutZ u)

def entryExt (s : Degree) (u : ℝ) := regular s (-cutT u) (cutS u) (1/2) (incomingR u)
def exitExt (s : Degree) (u : ℝ) := regular s (cutT u) (cutS u) (cutZ u) (outgoingR u)

theorem cut_unit (u : ℝ) : cutS u ^ 2 + cutT u ^ 2 = 1 := by
  unfold cutT cutS
  field_simp
  ring

theorem entry_eq (s : Degree) {u : ℝ} (hu : 0 < u) :
    entry s u = 3/2*cutS u*normFactor u * entryExt s u := by
  unfold entry entryExt
  apply transverse_regular
  · rw [neg_sq,cut_unit]
  · unfold cutS
    positivity
  · norm_num
  · unfold normFactor
    positivity
  · unfold normFactor cutT cutS
    field_simp
    ring
  · unfold incomingR cutT cutS
    field_simp
    ring

theorem exit_eq (s : Degree) {u : ℝ} (hu : 0 < u) :
    exit s u = 3/2*cutS u*normFactor u * exitExt s u := by
  unfold exit exitExt
  apply transverse_regular
  · exact cut_unit _
  · unfold cutS
    positivity
  · unfold cutZ
    positivity
  · unfold normFactor
    positivity
  · have h : √(cutZ u) = u^2 * √(1/2) := by
      rw [show cutZ u = (u^2)^2*(1/2) by unfold cutZ; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [h]
    unfold normFactor cutT cutS cutZ
    field_simp
    ring
  · unfold outgoingR cutT cutS cutZ
    field_simp
    ring

theorem entryExt_zero (s : Degree) :
    entryExt s 0 = slope s (5/2) * incoming s (1/2) := by
  rw [← incoming_eq]
  norm_num [entryExt,cutT,cutS,incomingR,regular,speed,velocity,longitudinal,omega]
  congr 1 <;> ring

theorem exitExt_zero (s : Degree) :
    exitExt s 0 = -factor (3/2) * slope s (1-3/2) := by
  rw [← transmitted s (by norm_num : (0:ℝ) < 3/2) (by norm_num)]
  norm_num [exitExt,cutT,cutS,cutZ,outgoingR,regular,speed,velocity,longitudinal,psi,omega]

theorem entryExt_continuous (s : Degree) : ContinuousAt (entryExt s) 0 := by
  unfold entryExt
  apply regular_continuous
  · unfold cutT
    fun_prop (disch := norm_num)
  · unfold cutS
    fun_prop (disch := norm_num)
  · fun_prop
  · unfold incomingR
    fun_prop
  · norm_num [cutS]
  · norm_num [cutT,speed]
  · norm_num [cutT,speed]

theorem exitExt_continuous (s : Degree) : ContinuousAt (exitExt s) 0 := by
  unfold exitExt
  apply regular_continuous
  · unfold cutT
    fun_prop (disch := norm_num)
  · unfold cutS
    fun_prop (disch := norm_num)
  · unfold cutZ
    fun_prop
  · unfold outgoingR
    fun_prop
  · norm_num [cutS]
  · norm_num [cutT,speed]
  · norm_num [cutT,speed]

theorem entryExt_nonzero (s : Degree) : entryExt s 0 ≠ 0 := by
  rw [entryExt_zero]
  have hi := incoming_slope s (by norm_num : (0:ℝ) < 3/2)
  rw [show (1+3/2:ℝ) = 5/2 by norm_num] at hi
  exact mul_ne_zero hi (by linarith [(incoming_bounds s).1])

theorem gain_limit (s : Degree) :
    Tendsto (fun u => exit s u / entry s u) (𝓝[>] 0) (𝓝 (raw s)) := by
  have hc := (exitExt_continuous s).div (entryExt_continuous s) (entryExt_nonzero s)
  have he : exitExt s 0 / entryExt s 0 = raw s := by
    rw [exitExt_zero, entryExt_zero, raw, transfer, show (1+3/2:ℝ) = 5/2 by norm_num]
    ring
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [Pi.div_apply, he] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  change 0 < u at hu
  rw [entry_eq s hu, exit_eq s hu]
  have h : 3/2 * cutS u * normFactor u ≠ 0 := by
    unfold cutS normFactor
    positivity
  exact (mul_div_mul_left _ _ h).symm

theorem eventually_raw_gains :
    ∀ᶠ u in 𝓝[>] (0:ℝ), |exit .quad u| < |entry .quad u| ∧
       8 * |entry .cube u| < |exit .cube u| := by
  have hn := (entryExt_continuous .quad).eventually_ne (entryExt_nonzero .quad)
  have hq := (gain_limit .quad).abs.eventually (gt_mem_nhds raw_quad)
  have hc := (gain_limit .cube).abs.eventually (lt_mem_nhds raw_gains.2)
  filter_upwards [self_mem_nhdsWithin, hq, hc, hn.filter_mono nhdsWithin_le_nhds]
    with u hu hq' hc' hn'
  change 0 < u at hu
  have h : entry .quad u ≠ 0 := by
    rw [entry_eq _ hu]
    unfold cutS normFactor
    positivity
  change |exit .quad u / entry .quad u| < 1 at hq'
  change 8 < |exit .cube u / entry .cube u| at hc'
  have hc0 : entry .cube u ≠ 0 := by
    intro hz
    norm_num [hz] at hc'
  rw [abs_div, div_lt_iff₀ (abs_pos.mpr h), one_mul] at hq'
  rw [abs_div, lt_div_iff₀ (abs_pos.mpr hc0)] at hc'
  exact ⟨hq', hc'⟩

end Transition.Weyl

