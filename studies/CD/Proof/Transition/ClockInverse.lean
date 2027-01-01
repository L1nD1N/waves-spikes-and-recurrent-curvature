module
public import Transition.ClockForward
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Topology.Order.MonotoneContinuity

@[expose] public section
noncomputable section
namespace Transition.Clock
open Real Set Tilt
open scoped Topology

open Function

/-! The inverse is taken on the whole open source interval. The target
closed interval lies in its interior, so the two endpoints have actual
two-sided derivatives. -/

def source (L : ℝ) := Ioo (-(L+2)) (L+2)
def inverse (L : ℝ) (R : ℝ → ℝ) := invFunOn (time R) (source L)

variable {L ε t : ℝ} {A : ℝ → Base ℝ} {R : ℝ → ℝ}

namespace Data

theorem covers (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    time R '' source L ∈ 𝓝 t := by
  have ha : -(L+2) ≤ L+2 := by linarith [h.length]
  have hl := (abs_le.mp (h.time_bound (left_mem_Icc.mpr ha))).2
  have hr := (abs_le.mp (h.time_bound (right_mem_Icc.mpr ha))).1
  rw [source,ContinuousOn.image_Ioo_of_strictMonoOn ha h.time_cont h.time_strict]
  exact Ioo_mem_nhds (by linarith [h.small,ht.1]) (by linarith [h.small,ht.2])

theorem inverse_mem (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    inverse L R t ∈ source L :=
  invFunOn_mem (mem_of_mem_nhds (h.covers ht))

theorem time_inverse (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    time R (inverse L R t) = t :=
  invFunOn_eq (mem_of_mem_nhds (h.covers ht))

theorem inverse_time (h : Data L ε A R) {u : ℝ} (hu : u ∈ source L) :
    inverse L R (time R u) = u :=
  (h.time_strict.injOn.mono Ioo_subset_Icc_self).leftInvOn_invFunOn hu

theorem inverse_strict (h : Data L ε A R) : StrictMonoOn (inverse L R) (time R '' source L) := by
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hlt
  rw [h.inverse_time hu,h.inverse_time hv]
  exact (h.time_strict.lt_iff_lt (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv)).mp hlt

theorem inverse_cont (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    ContinuousAt (inverse L R) t := by
  apply h.inverse_strict.continuousAt_of_image_mem_nhds (h.covers ht)
  rw [inverse,source,(h.time_strict.injOn.mono Ioo_subset_Icc_self).invFunOn_image (Subset.rfl)]
  exact isOpen_Ioo.mem_nhds (h.inverse_mem ht)

theorem radius_inverse (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    R (inverse L R t) = exp (-t) := by
  have he := h.time_inverse ht
  have hp := h.radius_pos (Ioo_subset_Icc_self (h.inverse_mem ht))
  rw [time] at he
  rw [← neg_eq_iff_eq_neg.mp he,exp_log hp]

theorem inverse_deriv (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    HasDerivAt (inverse L R) ((A (inverse L R t)).logRate (exp (-t)))⁻¹ t := by
  have hu := h.inverse_mem ht
  rw [← h.radius_inverse ht]
  apply HasDerivAt.of_local_left_inverse (h.inverse_cont ht) (h.time_deriv hu)
    (h.rate_pos (Ioo_subset_Icc_self hu)).ne'
  filter_upwards [h.covers ht] with y hy
  exact invFunOn_eq hy

theorem inverse_bound (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    |inverse L R t - t| ≤ 2 * loss L ε := by
  have hh := h.time_bound (Ioo_subset_Icc_self (h.inverse_mem ht))
  rwa [h.time_inverse ht,abs_sub_comm] at hh

theorem inverse_speed (h : Data L ε A R) (ht : t ∈ Icc (-L) L) :
    |deriv (inverse L R) t - 1| ≤ 4 * loss L ε ∧
    |(A (inverse L R t)).c / exp (-t) - 1| ≤ 4 * loss L ε := by
  have hu := Ioo_subset_Icc_self (h.inverse_mem ht)
  rw [(h.inverse_deriv ht).deriv,← h.radius_inverse ht]
  exact ⟨(h.rates hu).2,h.speed_ratio hu⟩

end Data
end Transition.Clock
