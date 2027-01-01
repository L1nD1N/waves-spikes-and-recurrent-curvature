module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Bianchi32.Flight.TrueFrame
open Set

/-! A uniform three-interval estimate for the normal velocity. The first
interval uses the lower bound zero for the log distance. In the second one
the velocity cannot remain small because there its derivative is positive.
The third one guarantees outward travel at a definite speed. -/

variable {f f' g g' : ℝ → ℝ} {a e S : ℝ}

theorem secant (hf : ∀ s, HasDerivAt f (f' s) s) {x y : ℝ} (hxy : x < y) :
    ∃ w ∈ Ioo x y, f' w * (y-x) = f y - f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  obtain ⟨w, hw, he⟩ := exists_hasDerivAt_eq_slope f f' hxy hc.continuousOn (fun s _ => hf s)
  exact ⟨w, hw, (eq_div_iff (sub_pos.mpr hxy).ne').mp he⟩

theorem travel (hf : ∀ s, HasDerivAt f (f' s) s)
    (hg : ∀ s, HasDerivAt g (g' s) s)
    (ha : 0 < a) (hS : 0 < S) (htime : 12 < a^2*S)
    (he : 0 ≤ e) (hsmall : e ≤ a) (hbudget : e*(3*S) ≤ a)
    (hstart : g 0 ≤ a*S) (hfloor : ∀ s, 0 ≤ g s)
    (hh : ∀ s ∈ Icc 0 (3*S),
      |f s| ≤ 6 ∧ -e ≤ f' s ∧ (|f s| ≤ 4*a → a^2 ≤ f' s) ∧ |g' s-f s| ≤ e) :
    a*S ≤ g (3*S) ∧ 2*a ≤ f (3*S) := by
  have drift : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 3*S → f x - a ≤ f y := by
    intro x y hx hxy hy
    rcases hxy.eq_or_lt with h|h
    · rw [h]; linarith only [ha]
    obtain ⟨w, hw, hw'⟩ := secant hf h
    have hu := (hh w ⟨hx.trans hw.1.le, hw.2.le.trans hy⟩).2.1
    linarith only [hw', mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left (show y-x ≤ 3*S by linarith only [hx,hy]) he, hbudget]
  obtain ⟨w, hw, hw'⟩ := secant hg hS
  have hgw : -a ≤ g' w := by
    apply le_of_mul_le_mul_right _ hS
    linarith only [hw', hstart, hfloor S]
  have hfw : -(2*a) ≤ f w := by
    have hu := (hh w ⟨hw.1.le, by linarith only [hw.2,hS]⟩).2.2.2
    linarith only [hgw, hsmall, (abs_le.mp hu).2]
  have high : 3*a ≤ f (2*S) := by
    by_contra! hlow
    obtain ⟨s, hs, hs'⟩ := secant hf (show S < 2*S by linarith only [hS])
    have hs0 : 0 ≤ s := hS.le.trans hs.1.le
    have hs1 : s ≤ 3*S := by linarith only [hS,hs.2]
    have h2 : 2*S ≤ 3*S := by linarith only [hS]
    have hfs : |f s| ≤ 4*a := by
      rw [abs_le]
      constructor
      · linarith only [ha, hfw, drift w s hw.1.le (hw.2.trans hs.1).le hs1]
      · linarith only [hlow, drift s (2*S) hs0 hs.2.le h2]
    have hp := (hh s ⟨hs0,hs1⟩).2.2.1 hfs
    have h6 := (abs_le.mp (hh S ⟨hS.le, by linarith only [hS]⟩).1).1
    have h6' := (abs_le.mp (hh (2*S) ⟨by linarith only [hS], h2⟩).1).2
    linarith only [htime, hs', h6, h6', mul_le_mul_of_nonneg_right hp hS.le]
  have out : ∀ y, 2*S ≤ y → y ≤ 3*S → 2*a ≤ f y := by
    intro y hy hy'
    linarith only [high, drift (2*S) y (by linarith only [hS]) hy hy']
  refine ⟨?_, out (3*S) (by linarith only [hS]) le_rfl⟩
  obtain ⟨s, hs, hs'⟩ := secant hg (show 2*S < 3*S by linarith only [hS])
  have hu := (hh s ⟨by linarith only [hS,hs.1], hs.2.le⟩).2.2.2
  have hp : a ≤ g' s := by
    linarith only [out s hs.1.le hs.2.le, hsmall, (abs_le.mp hu).1]
  linarith only [hfloor (2*S), hs', mul_le_mul_of_nonneg_right hp hS.le]

end Bianchi32.Flight.TrueFrame
