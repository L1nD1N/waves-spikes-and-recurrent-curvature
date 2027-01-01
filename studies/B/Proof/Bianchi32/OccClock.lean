module
public import Bianchi32.VolumeFlowDet
public import Bianchi32.GrowthTiny
public import Bianchi32.FlightBounds
public import Bianchi32.LogVolCoords
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal

def total (q : State) := mm q + 2 * ll q

theorem sector {x : Vec} (hx : x ∈ positiveData) (t : ℝ) : Sector (orbit x t) :=
  ⟨(orbit_path _).stays _,a_pos (orbit_path _) (orbit_pos _) _,r_pos ⟨x,hx⟩ _⟩

theorem total_nonneg {q : State} (h : Sector q) : 0 ≤ total q := by
  obtain ⟨hm,hu,hv⟩ := walls_nonneg h.1 h.2.2 h.2.1
  unfold vv at hv
  unfold total
  linarith

theorem exp_yy {q : State} (ha : 0 < q 5) : Real.cosh (yy q) = Real.exp (vv q) := by
  have he : Real.cosh (yy q) = amp q / q 5 := by
    rw [yy, Real.cosh_arsinh]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (div_nonneg (amp_pos ha).le ha.le)).mpr
    rw [div_pow,div_pow,amp_sq,Bsq]
    field_simp
    ring
  rw [he,vv,ll,uu,neg_div,sub_neg_eq_add,add_comm,←sub_eq_add_neg,Real.exp_sub,Real.exp_log ha]
  congr 1
  rw [←Real.log_sqrt (Bsq_pos ha).le]
  exact (Real.exp_log (amp_pos ha)).symm

theorem y_abs {q : State} (ha : 0 < q 5) : |yy q| ≤ vv q + 1 := by
  have h := Real.exp_abs_le (yy q)
  rw [show Real.exp (yy q) + Real.exp (-yy q) = 2*Real.cosh (yy q)
    by rw [Real.cosh_eq]; ring,exp_yy ha] at h
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,mul_comm]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1])
    (Real.exp_pos _).le)

theorem mono_S (x : Vec) : Monotone (Sclock x) := by
  intro a b hab
  exact Growth.mono_of_rate hab fun s _ => ⟨_,derivSclock x s,by unfold radial; positivity⟩

theorem S_nonneg (x : Vec) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Sclock x t :=
  (Sclock_zero x).symm.trans_le (mono_S x ht)

theorem clock_bounds {x : Vec} (hx : x ∈ positiveData) {t : ℝ} (ht : 0 ≤ t) :
    2*t ≤ total (orbit x t) + 3 * Sclock x t ∧
    total (orbit x t) ≤ total (orbit x 0) + 6*t := by
  let f s := total (orbit x s) + 3*Sclock x s
  have hc (s : ℝ) : HasDerivAt f (4 + orbit x s 0) s ∧
      2 ≤ 4 + orbit x s 0 ∧ 4 + orbit x s 0 ≤ 6 :=
    clock (orbit_path _) (sector hx s).2.2 (sector hx s).2.1 (derivSclock x s)
  have hlo : f 0 - 2*0 ≤ f t - 2*t :=
    Growth.mono_of_rate (g := fun a => f a - 2*a) ht fun a _ =>
      ⟨_,(hc a).1.sub ((hasDerivAt_id' a).const_mul 2),by linarith [(hc a).2.1]⟩
  have hhi : 6*0 - f 0 ≤ 6*t - f t :=
    Growth.mono_of_rate (g := fun a => 6*a - f a) ht fun a _ =>
      ⟨_,((hasDerivAt_id' a).const_mul 6).sub (hc a).1,by linarith [(hc a).2.2]⟩
  simp only [f,Sclock_zero] at hlo hhi
  constructor <;> linarith [total_nonneg (sector hx 0),S_nonneg x ht]

/-- A compact source with uniform escape and inverse Jacobian control. -/
structure Window (O : Set Data) where
  D : Set Vec
  C : ℝ
  compact : IsCompact D
  sub : D ⊆ Subtype.val '' O
  pos : 0 < μ D
  finite : μ D < ∞
  big : 1 ≤ C
  bound : ∀ x ∈ D, total (orbit x 0) ≤ C
  escape : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → t ≤ C + total (orbit x t)
  supp : ∀ x ∈ D, ∀ t : ℝ, 0 ≤ t → 1 + I (orbit x t) ≤ C * Real.exp (Sclock x t)

variable {O : Set Data} (W : Window O)

theorem Window.sector : W.D ⊆ positiveData := by
  intro x hx
  obtain ⟨d,_,rfl⟩ := W.sub hx
  exact d.property

theorem Window.return_bound {x : Vec} {s t : ℝ} (h : flow s x ∈ W.D)
    (h' : flow t x ∈ W.D) (hst : s ≤ t) : t-s ≤ 2*W.C := by
  have he := W.escape _ h _ (sub_nonneg.mpr hst)
  have he' := W.bound _ h'
  simp only [flow,ratio_shift,add_zero,add_sub_cancel] at he he'
  linarith

theorem Window.sample_total {x : Vec} (hx : x ∈ W.D) {θ T : ℝ}
    (hθ : θ ∈ Icc (1:ℝ) (11/10)) (hT : 2*W.C ≤ T) :
    T/2 ≤ total (orbit x (θ*T)) ∧ total (orbit x (θ*T)) ≤ 8*T := by
  have ht : 0 ≤ T := by linarith [W.big]
  have hs : T ≤ θ*T := le_mul_of_one_le_left ht hθ.1
  constructor
  · linarith [W.escape x hx _ (ht.trans hs)]
  · linarith [(clock_bounds (W.sector hx) (ht.trans hs)).2, W.bound x hx,
      mul_le_mul_of_nonneg_right hθ.2 ht]

end Bianchi32.Occ
