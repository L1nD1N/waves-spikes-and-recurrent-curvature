module
public import Repeated.HorizonSample
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace Repeated.Horizon
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Occ
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

/-! A sampled lower bound on −log A persists up to the loss in the
occupation clock. This gives a pointwise bound on the entire tail and
hence finite propagation distance in logarithmic group units. -/

variable {x : Vec}

theorem log_clock_mono (hx : x ∈ positiveData) :
    Monotone (fun t => ll (orbit x t) + Sclock x t) := by
  intro s t hst
  refine Growth.mono_of_rate (g := fun u => ll (orbit x u) + Sclock x u) hst ?_
  intro u _
  obtain ⟨hs,ha,_⟩ := sector hx u
  refine ⟨_,(derivL (orbit_path x) ha).add (derivSclock x u),?_⟩
  unfold dl
  linarith only [(abs_le.mp (BianchiPast.coord _ hs 1)).2]

private theorem dominates (j : ℕ) (hj : 4 ≤ j) :
    6144 * ((j:ℝ)+2) ≤ (32:ℝ)^j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j _ ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,Nat.cast_nonneg (α := ℝ) j]

private theorem tail_log_bound {t : ℝ} {j : ℕ} (hj : 4 ≤ j)
    (ht : 0 ≤ t) (hu : t/2 < (1024:ℝ)^(j+1)) :
    6 * Real.log (2+(⌈t⌉₊:ℝ)) ≤ 32^j := by
  have hh : 2 + (⌈t⌉₊:ℝ) ≤ (1024:ℝ)^(j+2) := by
    rw [show j+2 = j+1+1 by rfl,pow_succ]
    linarith only [hu, Nat.ceil_lt_add_one ht,
      one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1024) (n := j+1)]
  have he := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at he
  have hb : Real.log 1024 ≤ 1024 :=
    le_trans (Real.log_le_sub_one_of_pos (by norm_num)) (by norm_num)
  linarith only [he,dominates j hj,mul_le_mul_of_nonneg_left hb
    (by positivity : 0 ≤ (j:ℝ)+2)]

private theorem block {t : ℝ} {j : ℕ} (hx : x ∈ positiveData)
    (h : Deep x j) (hj : 4 ≤ j)
    (hl : (1024:ℝ)^j ≤ t/2) (hu : t/2 < (1024:ℝ)^(j+1))
    (hc : Sclock x ⌈t⌉₊ < 3 * Real.log (2+(⌈t⌉₊:ℝ))) :
    Real.sqrt t / 128 ≤ ll (orbit x t) ∧ 2 * Real.log t ≤ ll (orbit x t) := by
  have ht : 0 < t := by linarith only [hl,show 0 < (1024:ℝ)^j by positivity]
  obtain ⟨s,hs,hh⟩ := h
  have hs₀ : 0 ≤ s := (by positivity : (0:ℝ) ≤ 1024^j).trans hs.1
  have hm := log_clock_mono hx (show s ≤ t by linarith [hs.2])
  have hs' := S_nonneg x hs₀
  have hclock := mono_S x (Nat.le_ceil t)
  have he := tail_log_bound hj ht.le hu
  have hlog := Real.log_le_log ht (show t ≤ 2 + (⌈t⌉₊:ℝ) by linarith [Nat.le_ceil t])
  have hsqrt : Real.sqrt t ≤ 64*32^j := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (32:ℝ)^2 = 1024 by norm_num]
    rw [pow_succ] at hu
    linarith only [hu,ht]
  constructor <;> linarith only [hsqrt,he,hlog,hm,hs',hh,hclock,hc,show 0 < (32:ℝ)^j by positivity]

theorem tail (hx : x ∈ positiveData) (hc : Slow x) (hd : Sampled x) :
    ∀ᶠ t : ℝ in atTop, Real.sqrt t / 128 ≤ ll (orbit x t) ∧
      2 * Real.log t ≤ ll (orbit x t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hd.and (eventually_ge_atTop 4))
  obtain ⟨M,hM⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (2*(1024:ℝ)^N), eventually_ge_atTop (M:ℝ)] with t ht ht'
  have hn : (1024:ℝ)^N ≤ t/2 := by linarith
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1024)).trans hn) (by norm_num : (1:ℝ) < 1024)
  have hjN : N ≤ j := by
    by_contra! h
    exact hj'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1024) h).trans hn)
  have hM' : M ≤ ⌈t⌉₊ := Nat.cast_le.mp (ht'.trans (Nat.le_ceil t))
  exact block hx (hN j hjN).1 (hN j hjN).2 hj hj' (hM _ hM')

end Repeated.Horizon

namespace Repeated
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Occ
open Set Filter MeasureTheory

/-- Almost every interior solution has a stretched exponential tail. -/
theorem horizon_decay :
    ∀ᵐ x ∂volume, x ∈ positiveData → ∀ᶠ t : ℝ in atTop,
      orbit x t 5 ≤ Real.exp (-(Real.sqrt t / 128)) ∧ orbit x t 5 ≤ t^(-2:ℝ) := by
  filter_upwards [Horizon.sampled_ae] with x h hx
  obtain ⟨hc,hd⟩ := h hx
  filter_upwards [Horizon.tail hx hc hd, eventually_gt_atTop (0:ℝ)] with t ht ht'
  obtain ⟨h₁,h₂⟩ := ht
  unfold ll at h₁ h₂
  rw [Real.rpow_def_of_pos ht']
  have he := Real.exp_log (sector hx t).2.1
  constructor
  · exact he.symm.le.trans (Real.exp_le_exp.mpr (by linarith))
  · exact he.symm.le.trans (Real.exp_le_exp.mpr (by linarith))

/-- The spatial propagation horizon is finite in logarithmic group units. -/
theorem horizon :
    ∀ᵐ x ∂volume, x ∈ positiveData →
      IntegrableOn (fun t => orbit x t 5) (Ici (0:ℝ)) volume := by
  filter_upwards [horizon_decay] with x h hx
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((h hx).and (eventually_gt_atTop (0:ℝ)))
  have ht := (hT T le_rfl).2
  have hc : Continuous (fun t => orbit x t 5) := (continuous_apply _).comp (orbit_path x).cont
  have hf : IntegrableOn (fun t => orbit x t 5) (Ioi T) volume := by
    have hg := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ht
    apply Integrable.mono' hg hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hmem
    rw [Real.norm_eq_abs,abs_of_pos (sector hx t).2.1]
    exact (hT t (le_of_lt hmem)).1.2
  refine ((hc.integrableOn_Icc (a := 0) (b := T)).union hf).mono_set ?_
  intro t ht'
  exact (le_or_gt t T).imp (fun h => ⟨ht',h⟩) (fun h => h)

end Repeated
