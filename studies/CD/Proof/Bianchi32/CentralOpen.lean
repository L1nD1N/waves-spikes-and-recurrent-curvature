module
public import Bianchi32.CentralCoords

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! A common chart radius on compact sets of good centers, measured
in normalized logarithmic positions and exact unit velocities. -/

abbrev Triple := Fin 3 → ℝ
abbrev Pair3 := Triple × Triple

def pack (Y : W) : Triple := ![Y.m,Y.u,Y.v]
def get (z : Triple) : W := ⟨z 0,z 1,z 2⟩
def atCenter (c : Center) : Pair3 := (pack (loc c),pack (wave (c 0)))
def backVec (z : Pair3) : Triple := pack (rear (get z.1) (get z.2))
def supp (z : Pair3) := J (get z.1) (get z.2)
def size (z : Triple) := height (get z)
def cosAngle (z : ℝ × Triple) := dot z.1 (get z.2)
def sinAngle (z : ℝ × Triple) := cross z.1 (get z.2)

@[simp] theorem get_pack (Y : W) : get (pack Y) = Y := rfl
@[simp] theorem get_rear (z : Pair3) : get (backVec z) = rear (get z.1) (get z.2) := rfl

theorem atCenter_cont : Continuous atCenter := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [loc,pack,Transport.line,mulW,joint,wave,ray] <;> fun_prop
  · apply continuous_pi
    intro i
    fin_cases i <;> simp [pack,wave,ray] <;> fun_prop

theorem supp_smooth : ContDiff ℝ 1 supp := by
  unfold supp J gram X Z height get
  fun_prop

theorem size_smooth : ContDiff ℝ 1 size := by
  unfold size height get
  fun_prop

theorem cosAngle_smooth : ContDiff ℝ 1 cosAngle := by
  unfold cosAngle dot sine cosine X Z get
  fun_prop

theorem sinAngle_smooth : ContDiff ℝ 1 sinAngle := by
  unfold sinAngle cross sine cosine X Z get
  fun_prop

theorem backVec_smooth : ContDiff ℝ 1 backVec := by
  have hj : ContDiff ℝ 1 (fun z : Pair3 => J (get z.1) (get z.2)) := supp_smooth
  have hg : ContDiff ℝ 1 (fun z : Pair3 => gram (get z.1) (get z.1)) :=
    supp_smooth.comp (f := fun z : Pair3 => (z.1,z.1)) (by fun_prop)
  unfold get at hj hg
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [backVec,pack,rear,minus,mulW,get] <;> fun_prop

def chartDomain := {z : Center × (Pair3 × ℝ) |
  z.2.2 < supp z.2.1 ∧ 0 < size (backVec z.2.1) ∧
  0 < cosAngle (z.1 0, z.2.1.2) ∧ 0 < cosAngle (z.1 1,backVec z.2.1)}

theorem domain_open : IsOpen chartDomain := by
  have hz : Continuous (fun z : Center × (Pair3 × ℝ) => z.2.1) := by fun_prop
  have hb := backVec_smooth.continuous.comp hz
  have hf : Continuous (fun z : Center × (Pair3 × ℝ) => cosAngle (z.1 0,z.2.1.2)) :=
    cosAngle_smooth.continuous.comp (f := fun z : Center × (Pair3 × ℝ) => (z.1 0,z.2.1.2))
      (by fun_prop)
  have hc : Continuous (fun z : Center × (Pair3 × ℝ) => cosAngle (z.1 1,backVec z.2.1)) :=
    cosAngle_smooth.continuous.comp
      (((continuous_apply (1 : Fin 4)).comp continuous_fst).prodMk hb)
  exact (isOpen_lt (continuous_snd.comp continuous_snd) (supp_smooth.continuous.comp hz)).inter
    ((isOpen_lt continuous_const (size_smooth.continuous.comp hb)).inter
      ((isOpen_lt continuous_const hf).inter (isOpen_lt continuous_const hc)))

variable {E : Set ℝ} {C : Set Center}

theorem chart_radius (hc : IsCompact C) (hg : ∀ c ∈ C, Good E c) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ C, ∀ z : Pair3, dist z (atCenter c) ≤ r →
      Regular c (get z.1) (get z.2) ∧ r < supp z := by
  let shift := fun z : Center × (Pair3 × ℝ) => (z.1,(z.2.1 + atCenter z.1,z.2.2))
  have hs : Continuous shift := by
    have := atCenter_cont
    unfold shift
    fun_prop
  have he : C ×ˢ {(0 : Pair3 × ℝ)} ⊆ shift ⁻¹' chartDomain := by
    rintro ⟨c,z⟩ ⟨hc',hz⟩
    change z = 0 at hz
    subst z
    have h := regular_loc (hg c hc')
    change (c,(0 + atCenter c,(0:ℝ))) ∈ chartDomain
    rw [zero_add]
    exact ⟨h.supp,h.ht,h.fwd,h.bwd⟩
  obtain ⟨u,v,_,hv,h₁,h₂,h₃⟩ := generalized_tube_lemma hc isCompact_singleton
    (domain_open.preimage hs) he
  obtain ⟨r,hr,hv'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (h₂ rfl))
  refine ⟨r,hr,?_⟩
  intro c hc' z hz
  have hy : (z - atCenter c,r) ∈ v := by
    apply hv'
    rw [Metric.mem_closedBall,Prod.dist_eq]
    change max (dist (z-atCenter c) 0) (dist r 0) ≤ r
    rw [dist_eq_norm,sub_zero,← dist_eq_norm,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact max_le hz le_rfl
  have h := h₃ (show (c,(z - atCenter c,r)) ∈ u ×ˢ v from ⟨h₁ hc',hy⟩)
  change (c, (z-atCenter c+atCenter c,r)) ∈ chartDomain at h
  rw [sub_add_cancel] at h
  exact ⟨⟨hr.trans h.1,h.2.1,h.2.2.1,h.2.2.2⟩,h.1⟩

theorem pack_dist {Y P : W} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |coord i Y - coord i P| ≤ r) : dist (pack Y) (pack P) ≤ r := by
  apply (dist_pi_le_iff hr).mpr
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact h .frame1
  · exact h .frame3
  · exact h .curvature

theorem radius (hc : IsCompact C) (hg : ∀ c ∈ C, Good E c) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ C, ∀ Y P : W,
      (∀ i, |coord i Y - coord i (loc c)| ≤ r) →
      (∀ i, |coord i P - coord i (wave (c 0))| ≤ r) →
      Regular c Y P ∧ r < J Y P := by
  obtain ⟨r,hr,hh⟩ := chart_radius hc hg
  refine ⟨r,hr,?_⟩
  intro c hc' Y P hy hp
  apply hh c hc' (pack Y,pack P)
  rw [Prod.dist_eq]
  exact max_le (pack_dist hr.le hy) (pack_dist hr.le hp)

end Bianchi32.Central.Final
