module
public import Transition.JointSpectral
public import Transition.JointSmall
public import Transition.JointFinite
public import Transition.JointLarge
public import Transition.JointWeight
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter Set
open scoped Matrix Real Topology

/-! The two frequency ranges. The ultrafilter is used only to take
limits in compact intervals. In particular there is no a priori
relationship between the frequency and the two symmetric cuts. -/

variable {m : ℝ} {b : ℝ → Frame} {κ L : ℕ → ℝ} {f : Ultrafilter ℕ}

theorem high (h : Basis m b) (hL : Tendsto L (f : Filter ℕ) atTop)
    (hs : ∀ᶠ i in (f : Filter ℕ), 1 ≤ κ i) :
    Tendsto (fun i => error m b (κ i) (L i)) (f : Filter ℕ) (𝓝 0) := by
  have hx : Tendsto (fun i => zin (κ i) (L i)) (f : Filter ℕ) atTop := by
    refine tendsto_atTop_mono' _ ?_ (Real.tendsto_exp_atTop.comp hL)
    filter_upwards [hs] with i hi
    exact le_mul_of_one_le_left (Real.exp_pos (L i)).le hi
  have hin := plain_large h hL hx false
  have hyp : ∀ᶠ i in (f : Filter ℕ), 0 < zout (κ i) (L i) :=
    hs.mono (fun _ hi => zout_pos (zero_lt_one.trans_le hi) _)
  rcases positive_cases hyp with hy|hy|⟨y,hp,hy⟩
  · have ha := high_power h.pos hL zero_lt_one (hy.eventually (eventually_ge_atTop _))
    exact raw_error h.pos hs ha hin (by rw [outAt_zero]; exact plain_large h hL hy true)
  · have hb : ∀ᶠ i in (f : Filter ℕ), ((κ i)^m)⁻¹ ∈ Icc (0:ℝ) 1 := by
      filter_upwards [hs] with i hi
      have hp := Real.one_le_rpow hi h.pos.le
      exact ⟨inv_nonneg.mpr (zero_le_one.trans hp),inv_le_one_of_one_le₀ hp⟩
    obtain ⟨a,_,ha⟩ := bounded_limit hb
    exact raw_error h.pos hs ha hin (plain_small h hL hs hy ha)
  · have ha := high_power h.pos hL (half_pos hp)
      ((hy.eventually (lt_mem_nhds (half_lt_self hp))).mono fun _ h' => h'.le)
    exact raw_error h.pos hs ha hin (by rw [outAt_zero]; exact plain_finite h hL hp hy true)

theorem low_range (h : Basis m b) (hL : Tendsto L (f : Filter ℕ) atTop)
    (hk : ∀ᶠ i in (f : Filter ℕ), 0 < κ i) (hs : ∀ᶠ i in (f : Filter ℕ), κ i ≤ 1) :
    Tendsto (fun i => error m b (κ i) (L i)) (f : Filter ℕ) (𝓝 0) ∧
    Tendsto (fun i => scaledAt m b (κ i) (L i) - law m b (zin (κ i) (L i)))
      (f : Filter ℕ) (𝓝 0) := by
  have ho := plus_small h hL hk hs
  obtain ⟨a,ha,ht⟩ := bounded_limit (u := κ) (a := 0) (b := 1)
    ((hk.and hs).mono fun _ hh => ⟨hh.1.le,hh.2⟩)
  have hi (hx : Tendsto (fun i => zin (κ i) (L i)) (f : Filter ℕ) atTop) :
      Tendsto (fun i => scaledAt m b (κ i) (L i)) (f : Filter ℕ) (𝓝 (outAt m 1)) := by
    simpa only [inv_one,mul_one] using scale_limit isUnit_one (minus_large h hL hk hs hx) ho
  have hp : ∀ᶠ i in (f : Filter ℕ), 0 < zin (κ i) (L i) :=
    hk.mono fun _ hk' => zin_pos hk' _
  constructor
  · rcases ha.1.eq_or_lt with hz|hz
    · subst a
      rcases positive_cases hp with hx|hx|⟨x,hx,hx'⟩
      · exact weight_small h hL hk hs ht (hi hx) rfl
      · exact weight_small h hL hk hs ht
          (scale_limit (isUnit_jumpZero m) (minus_zero h hL hk hx) ho)
          (jump_entry _ _ _ _ _)
      · exact weight_small h hL hk hs ht
          (scale_limit (isUnit_jumpAt m b x) (minus_finite h hL hk hx hx') ho)
          (jumpAt_entry _ _ _)
    · exact weight_regular h hL hk hs ht hz
        (hi (Tendsto.pos_mul_atTop hz ht (Real.tendsto_exp_atTop.comp hL)))
  · rcases positive_cases hp with hx|hx|⟨x,hx,hx'⟩
    · exact lossless_low isUnit_one (minus_large h hL hk hs hx) ho (jump_large h hx)
    · exact lossless_low (isUnit_jumpZero m) (minus_zero h hL hk hx) ho (jump_zero h hx)
    · exact lossless_low (isUnit_jumpAt m b x) (minus_finite h hL hk hx hx') ho
        (jump_finite h hx hx')

end Transition.Joint
