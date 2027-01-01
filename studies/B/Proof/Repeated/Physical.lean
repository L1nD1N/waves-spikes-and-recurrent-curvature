module
public import Repeated.Restore
public import Repeated.Reconstruct
public import Repeated.Phase
public import Repeated.FixedPair
public import Repeated.RegularTransfer

@[expose] public section
noncomputable section
namespace Repeated
open Transition.Tilt BianchiAttractor
open scoped Matrix.Norms.Elementwise

/-! # A single constrained solution in the original tilted phase

Each gauge representative is fixed only at the initial time. Both
undifferentiated shape amplitudes solve their time evolution and spatial
reconstruction equations. -/

def firstShape (x : Data) (k : ℝ) (m : ℝ → Mode ℂ) (t : ℝ) :=
  (state x t).pRead (freq k) (m t)

def secondShape (x : Data) (k : ℝ) (m : ℝ → Mode ℂ) (t : ℝ) :=
  (state x t).qRead (freq k) (m t) (firstShape x k m t)

structure Physical (x : Data) (k s : ℝ) (v : Wave) (m : ℝ → Mode ℂ) : Prop where
  initial : m s = (state x s).lift (freq k) v
  mode : ∀ t, HasDerivAt m (speed x t • ((state x t).rhs (freq k) (m t))) t
  momentum : ∀ t, (state x t).lin (freq k) (m t) = 0
  projected : ∀ t, (state x t).f (freq k) (m t) = raw x k s v t
  spatial : ∀ t,
    (state x t).pError (freq k) (m t) (firstShape x k m t) = 0 ∧
    (state x t).qError (freq k) (m t) (firstShape x k m t) (secondShape x k m t) = 0
  first : ∀ t, HasDerivAt (firstShape x k m) (speed x t * Base.pRate (m t)) t
  second : ∀ t, HasDerivAt (secondShape x k m) (speed x t *
    (state x t).qRate (m t) (firstShape x k m t) (secondShape x k m t)) t

variable {x : Data} {k s t : ℝ} {v : Wave} {m : ℝ → Mode ℂ}

theorem realization (hx : x ∈ positiveData) (hk : k ≠ 0) (s : ℝ) (v : Wave) :
    ∃ m : ℝ → Mode ℂ, Physical x k s v m := by
  obtain ⟨m,hi,hm⟩ := restored hx hk s (raw x k s v) (raw_deriv hx hk s v)
  rw [raw_self hx hk] at hi
  exact ⟨m,hi,fun t => (hm t).1,fun t => (hm t).2.1,fun t => (hm t).2.2,
    fun t => (Base.recover_fourier _ k (interior hx t).c hk (m t) _ _).mpr ⟨rfl,rfl⟩,
    fun t => primitive_deriv hx hk t (hm t).1, fun t => shape_deriv hx hk t (hm t).1⟩

theorem Physical.fixed (h : Physical x k s v m) (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : rate (state x t) ≠ 0) (y : ℂ) :
    fixedReadout (state x t) (freq k) (m t) y =
      unphase x k s t • (measured x k s t).mulVec v := by
  let a := tilt (vi (orbit x t))
  have hi := interior hx t
  have hc : (state x t).c ≠ 0 := Complex.ofReal_ne_zero.mpr hi.c
  have he : 1 - (state x t).e^2 ≠ 0 := Base.toComplex_tilt _ hi.e
  have hd : (state x t).denom (freq k) ≠ 0 := a.denom_ne k hk
  have hD : (state x t).coeff (freq k) ≠ 0 := a.coeff_ne k hk hi.c
  rw [fixedReadout_eq _ _ (state_h x t) hc (freq_ne hk) he (state_Z hx t) ht
    hi.constraint hd hD _ (h.momentum t), h.projected, ← observation_apply, raw,
    Matrix.mulVec_smul, measured, ← Matrix.mulVec_mulVec]
  rfl

theorem Physical.pair (h : Physical x k s v m) (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : (state x t).U 3 ≠ 0) :
    pairReadout (state x t) (freq k) (m t) =
      unphase x k s t • (relMeasured x k s t).mulVec v := by
  let a := tilt (vi (orbit x t))
  have hi := interior hx t
  have hc : (state x t).c ≠ 0 := Complex.ofReal_ne_zero.mpr hi.c
  have he : 1 - (state x t).e^2 ≠ 0 := Base.toComplex_tilt _ hi.e
  have hd : (state x t).denom (freq k) ≠ 0 := a.denom_ne k hk
  have hD : (state x t).coeff (freq k) ≠ 0 := a.coeff_ne k hk hi.c
  have hq : freq k + 3 ≠ 0 := by
    intro hz
    exact hk (by simpa [freq] using congrArg Complex.im hz)
  rw [pairReadout_eq _ _ (state_h x t) hc (freq_ne hk) he (state_Z hx t) ht
    hi.constraint hd hD hq _ (h.momentum t), h.projected, ← relational_apply, raw,
    Matrix.mulVec_smul, relMeasured, ← Matrix.mulVec_mulVec]
  rfl

/-- The measuring point and first variation of the clock derivative
are arbitrary. Two derivatives of the same real wave supply the quadratures. -/
def decoded (x : Data) (k : ℝ) (m : ℝ → Mode ℂ) (t : ℝ) (y : ℂ) (u : ℝ) : Wave :=
  fun i => jetDecode k u (intrinsicSignals (state x t) k (m t) y i)

theorem Physical.decoded_eq (h : Physical x k s v m) (hx : x ∈ positiveData) (hk : k ≠ 0)
    (ht : rate (state x t) ≠ 0) (y : ℂ) (u : ℝ) :
    decoded x k m t y u = unphase x k s t • (measured x k s t).mulVec v := by
  rw [← h.fixed hx hk ht y]
  funext i
  exact jetDecode_realSignal hk u _

end Repeated
