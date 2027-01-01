module
public import Bianchi32.Lorentz
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace Bianchi32.Aim
open Set Filter
open scoped Topology

/-! Local (unfolded) chart for the last ordinary leg. q and p are real
upper-half-plane boundary coordinates, not Euclidean angular coordinates.
We divide the position by the positive coefficient of hp(q,0). -/

def hitM (q p : ℝ) : ℝ := (q^2-1)/(1-p^2)
def hitV (q p : ℝ) : ℝ := -q/p
def before (q p δ : ℝ) := min (hitM q p) (hitV q p) - δ
def pos (q p δ : ℝ) := joint (hp q 0) (hp p 0) (before q p δ)
def dirM (p : ℝ) := (hp p 0).m/height (hp p 0)
def dirV (p : ℝ) := (hp p 0).v/height (hp p 0)
def focus (q : ℝ) := -1/q
def rangeOK (p : ℝ) := p ∈ Icc (39/100 : ℝ) (41/100)
def preimage (t : ℝ) (k : ℕ) := (5*(t-k)-2)/(1-2*(t-k))

theorem incidence (p : ℝ) (hp' : rangeOK p) :
    1/2 < 1-p^2 ∧ 1-p^2 < 1 ∧ 1/2 < 2*p ∧ 2*p < 1 ∧
    dirM p < -151/100 ∧ dirV p < -151/100 := by
  obtain ⟨hl,hr⟩ := hp'
  have hu : p^2 ≤ (41/100:ℝ)^2 := by nlinarith
  have hd : 0 < height (hp p 0) := by
    simp only [hp,height]
    nlinarith
  have hl' : 0 ≤ (p-39/100)*(41/100-p) :=
    mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith, by nlinarith, by linarith, by linarith,
      (div_lt_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩ <;>
    simp only [hp,height] <;> linarith

theorem order (q p : ℝ) (hq : q < -2) (hp' : rangeOK p) :
    (hitM q p < hitV q p ↔ p < focus q) ∧
    (hitV q p < hitM q p ↔ focus q < p) := by
  have h1 : 0 < 1-p^2 := by linarith [(incidence p hp').1]
  have h2 : 0 < p := by linarith [hp'.1]
  have h3 : 0 < p-q := by linarith
  have h4 : q < 0 := by linarith
  unfold hitM hitV focus
  rw [div_lt_div_iff₀ h1 h2,div_lt_div_iff₀ h2 h1,lt_div_iff_of_neg h4,
    div_lt_iff_of_neg h4]
  constructor <;> constructor <;> intro h
  · apply lt_of_mul_lt_mul_left _ h3.le
    linarith only [h]
  · linarith only [mul_lt_mul_of_pos_left h h3]
  · apply lt_of_mul_lt_mul_left _ h3.le
    linarith only [h]
  · linarith only [mul_lt_mul_of_pos_left h h3]

theorem walls (q p δ : ℝ) (hp' : rangeOK p) :
    (pos q p δ).m = (1-p^2)*(hitM q p - before q p δ) ∧
    (pos q p δ).v = (2*p)*(hitV q p - before q p δ) := by
  have h1 : 0 < 1-p^2 := by linarith [(incidence p hp').1]
  have h2 : 0 < p := by linarith [hp'.1]
  simp only [pos,joint,hp,hitM,hitV]
  constructor <;> field_simp <;> ring

theorem margins (q p δ : ℝ) (hp' : rangeOK p) (hd : 0 < δ) :
    δ/2 < (pos q p δ).m ∧ δ/2 < (pos q p δ).v := by
  obtain ⟨ha,_,hb,_⟩ := incidence p hp'
  rw [(walls q p δ hp').1,(walls q p δ hp').2]
  unfold before
  constructor
  · nlinarith only [mul_lt_mul_of_pos_right ha hd,
      mul_le_mul_of_nonneg_left (min_le_left (hitM q p) (hitV q p))
        (show 0 ≤ 1-p^2 by linarith)]
  · nlinarith only [mul_lt_mul_of_pos_right hb hd,
      mul_le_mul_of_nonneg_left (min_le_right (hitM q p) (hitV q p))
        (show 0 ≤ 2*p by linarith)]

theorem opposite (q l r δ : ℝ) (hl : rangeOK l) (hr : rangeOK r)
    (hd : 0 < δ) (h1 : 40*δ < hitV q l - hitM q l)
    (h2 : 40*δ < hitM q r - hitV q r) :
    (pos q l δ).m < δ ∧ 20*δ < (pos q l δ).v ∧
    (pos q r δ).v < δ ∧ 20*δ < (pos q r δ).m := by
  obtain ⟨_,ha,hb,_⟩ := incidence l hl
  obtain ⟨hc,_,_,he,_⟩ := incidence r hr
  rw [(walls q l δ hl).1,(walls q l δ hl).2,
      (walls q r δ hr).1,(walls q r δ hr).2]
  simp only [before,min_eq_left (show hitM q l ≤ hitV q l by linarith),
    min_eq_right (show hitV q r ≤ hitM q r by linarith)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right ha hd]
  · linarith only [h1,hd,mul_lt_mul_of_pos_right hb
      (show 0 < hitV q l-(hitM q l-δ) by linarith)]
  · linarith only [mul_lt_mul_of_pos_right he hd]
  · linarith only [h2,hd,mul_lt_mul_of_pos_right hc
      (show 0 < hitM q r-(hitV q r-δ) by linarith)]

/-- The projective point of simultaneous arrival is exactly i. -/
theorem vertex (q : ℝ) (hq : q < -2) :
    joint (hp q 0) (hp (focus q) 0) (q^2) = ⟨0,1+q^2,0⟩ := by
  have hn : q ≠ 0 := by linarith
  simp only [hp,focus,joint,W.mk.injEq]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

def B0 (p : ℝ) := (p+2)/(2*p+5)
def forward (a b c d t : ℝ) (k : ℕ) :=
  let v := k+B0 (focus (preimage t k))
  (a*v+b)/(c*v+d)

/-- The folded backward point, for an arbitrary finite t = A⁻¹q*.
The two exact inverses require no limiting symbolic dynamics. -/
theorem folded (t : ℝ) (k : ℕ) (hk : t+10 < k) :
    let q := preimage t k
    B0 q + k = t ∧ q < -2 ∧ 39/100 < focus q ∧ focus q < 41/100 := by
  have hh : 0 < 1-2*(t-k) := by linarith
  have hl : -5/2 < preimage t k := (lt_div_iff₀ hh).mpr (by linarith)
  have hu : preimage t k < -247/100 := (div_lt_iff₀ hh).mpr (by linarith)
  have hd : 0 < 2*preimage t k+5 := by linarith
  have hn : preimage t k < 0 := by linarith
  refine ⟨?_,by linarith, (lt_div_iff_of_neg hn).mpr (by linarith),
    (div_lt_iff_of_neg hn).mpr (by linarith)⟩
  rw [←eq_sub_iff_add_eq]
  apply (div_eq_iff hd.ne').mpr
  have hi : preimage t k * (1-2*(t-k)) = 5*(t-k)-2 := div_mul_cancel₀ _ hh.ne'
  linarith only [hi]

/-- Directions of the aimed rays approach an arbitrary selected rational
from within the requested forward interval. This is the real chart
calculation for A T^k B₀. -/
theorem target (a b c d t l r : ℝ) (hdet : a*d-b*c=1) (hc : 0 < c)
    (hl : l < a/c) (hr : a/c < r) :
    ∀ᶠ k : ℕ in atTop, forward a b c d t k ∈ Ioo l r ∧
      preimage t k < -2 ∧ focus (preimage t k) ∈ Ioo (39/100:ℝ) (41/100) := by
  have hpos : 0 < a-l*c := sub_pos.mpr ((lt_div_iff₀ hc).mp hl)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (t+10)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((l*d-b)/(a-l*c))),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (-d/c))] with k hk h1 h2
  obtain ⟨_,hq,hp,hs⟩ := folded t k hk
  let v := k+B0 (focus (preimage t k))
  have hv : (k : ℝ) < v := lt_add_of_pos_right _ (div_pos (by linarith) (by linarith))
  have hd : 0 < c*v+d := by linarith only [(div_lt_iff₀ hc).mp (h2.trans hv)]
  refine ⟨⟨(lt_div_iff₀ hd).mpr ?_,lt_trans ?_ hr⟩, hq,hp,hs⟩
  · linarith only [(div_lt_iff₀ hpos).mp (h1.trans hv)]
  · apply (div_lt_div_iff₀ hd hc).mpr
    linarith only [hdet]

end Bianchi32.Aim
