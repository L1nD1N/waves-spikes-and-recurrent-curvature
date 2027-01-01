module
public import Bianchi32.Residual
public import Bianchi32.Support

@[expose] public section
noncomputable section
namespace Bianchi32
open BianchiZero BianchiPast BianchiAttractor Set Filter Metric
open scoped Topology

/-! Exact two-wall activation. No hypotheses about the asymptotic motion
or the itinerary of the entering state occur in these differential estimates. -/
inductive Lane where
  | frame | curve

namespace Lane
def slope : Lane → State → ℝ
  | frame, q => q 0 + 2*q 1
  | curve, q => 2 + 2*q 0

def logWall : Lane → State → ℝ
  | frame => mm
  | curve => vv

def size : Lane → State → ℝ
  | frame, q => q 2 ^ 2
  | curve, q => ee q

def speed : Lane → State → ℝ
  | frame => dm
  | curve => dv

def slopeRate : Lane → State → ℝ
  | frame, q => field q 0 + 2*field q 1
  | curve, q => 2*field q 0

def potential (i : Lane) (q : State) := i.slope q ^ 2 + 12 * i.size q

def edge : ℝ := Real.log 8 / 2

variable {q : State} {f : ℝ → State} {t : ℝ}

theorem size_exp (i : Lane) (ha : 0 < q 5) (hr : 0 < q 2) :
    i.size q = Real.exp (-2*i.logWall q) := by
  cases i
  · simp only [size,logWall,mm]
    rw [show -2 * -Real.log (q 2) = Real.log (q 2) * 2 by ring,
      mul_comm,two_mul,Real.exp_add,←sq,Real.exp_log hr]
  · have hb := Bsq_pos ha
    simp only [size,logWall,vv,ll,uu,ee]
    rw [show -2*(-Real.log (q 5) - -Real.log (Bsq q)/2) =
      2 * Real.log (q 5) - Real.log (Bsq q) by ring,Real.exp_sub,two_mul,Real.exp_add,←sq,
      Real.exp_log ha, Real.exp_log hb]

theorem size_cut (i : Lane) (ha : 0 < q 5) (hr : 0 < q 2) (he : edge ≤ i.logWall q) :
    i.size q ≤ 1/8 := by
  rw [size_exp i ha hr,show (1:ℝ)/8 = Real.exp (-2*edge) by
    rw [edge,show (-2:ℝ)*(Real.log 8 / 2) = -Real.log 8 by ring,Real.exp_neg,
      Real.exp_log (by norm_num : (0:ℝ)<8),one_div]]
  exact Real.exp_le_exp.mpr (by linarith)

theorem speed_bound (i : Lane) (hs : q ∈ space) (ha : 0 < q 5) :
    -8 ≤ i.speed q ∧ i.speed q ≤ i.slope q ∧ i.slope q ≤ 8 := by
  have hx := abs_le.mp (BianchiPast.coord q hs 0)
  have hz := abs_le.mp (BianchiPast.coord q hs 1)
  have hρ : 0 ≤ radial q := by unfold radial; positivity
  have hρ' : radial q ≤ 1 := by
    have hg := hs.1
    unfold gauss at hg
    unfold radial
    nlinarith only [hg,sq_nonneg (q 0+q 1),sq_nonneg (q 0),sq_nonneg (q 1),
      sq_nonneg (q 2),sq_nonneg (q 3)]
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le
  have he' : ee q ≤ 1 := by linarith [hsq ha,sq_nonneg (hh q)]
  cases i <;> simp only [speed,slope,dm,dv] <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem slope_bound (i : Lane) (hs : q ∈ space) (ha : 0 < q 5) (hi : i.slope q ≤ 0) :
    i.slopeRate q ≤ 12*i.size q := by
  have hρ : 0 ≤ radial q := by unfold radial; positivity
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le
  have hn : q 4^2 ≤ ee q := by
    rw [← s_norm ha]
    have hb : ss q^2 ≤ 1 := by
      nlinarith only [sphere hs ha,sq_nonneg (zz q),sq_nonneg (q 2),Bsq_pos ha]
    exact mul_le_of_le_one_left he hb
  have h := mul_nonpos_of_nonneg_of_nonpos hρ hi
  cases i <;> simp [slopeRate,field,slope,size,radial] at h ⊢ <;>
    nlinarith only [h,hn,sq_nonneg (q 5),sq_nonneg (q 3)]

theorem log_deriv (i : Lane) (h : Path f) (ha : 0 < f t 5) (hr : 0 < f t 2) :
    HasDerivAt (fun s => i.logWall (f s)) (i.speed (f t)) t := by
  cases i
  · exact derivM h hr
  · exact derivV h ha

theorem slope_deriv (i : Lane) (h : Path f) (t : ℝ) :
    HasDerivAt (fun s => i.slope (f s)) (i.slopeRate (f t)) t := by
  cases i
  · exact (h.at_i t 0).add ((h.at_i t 1).const_mul 2)
  · exact ((h.at_i t 0).const_mul 2).const_add 2

theorem size_deriv (i : Lane) (h : Path f) (ha : ∀ s, 0 < f s 5)
    (hr : ∀ s, 0 < f s 2) (t : ℝ) :
    HasDerivAt (fun s => i.size (f s)) (-2*i.speed (f t)*i.size (f t)) t := by
  have he : (fun s => i.size (f s)) = (fun s => Real.exp (-2*i.logWall (f s))) :=
    funext fun s => i.size_exp (ha s) (hr s)
  rw [he,size_exp i (ha t) (hr t)]
  convert! ((i.log_deriv h (ha t) (hr t)).const_mul (-2)).exp using 1
  ring

theorem potential_deriv (i : Lane) (h : Path f) (ha : ∀ s, 0 < f s 5)
    (hr : ∀ s, 0 < f s 2) (t : ℝ) :
    HasDerivAt (fun s => i.potential (f s))
      (2*i.slope (f t)*i.slopeRate (f t) - 24*i.speed (f t)*i.size (f t)) t := by
  convert! ((i.slope_deriv h t).pow 2).add ((i.size_deriv h ha hr t).const_mul 12) using 1
  simp
  ring

theorem potential_nondecreasing (i : Lane) (h : Path f) (ha : ∀ s, 0 < f s 5)
    (hr : ∀ s, 0 < f s 2) (t : ℝ) (hi : i.slope (f t) ≤ 0) :
    0 ≤ deriv (fun s => i.potential (f s)) t := by
  rw [(i.potential_deriv h ha hr t).deriv]
  have h1 := mul_le_mul_of_nonpos_left (i.slope_bound (h.stays t) (ha t) hi) hi
  have hp : 0 < i.size (f t) := by rw [size_exp i (ha t) (hr t)]; positivity
  have h2 := mul_le_mul_of_nonneg_right (i.speed_bound (h.stays t) (ha t)).2.1 hp.le
  linarith only [h1,h2]

end Lane
end Bianchi32

