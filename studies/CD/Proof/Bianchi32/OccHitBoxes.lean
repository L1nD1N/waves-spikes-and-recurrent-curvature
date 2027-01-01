module
public import Bianchi32.OccHitTests

@[expose] public section
noncomputable section
namespace Bianchi32.Occ.Hit
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory
open scoped ENNReal Real Classical

/-! A grid point shortly after a bad entry lies in a fixed union of
four-dimensional boxes. The active width is constant. A second log
width or the angular width gains a factor of the small parameter a. -/

def logs (x : Vec) : W := ⟨x 0,x 1,x 2⟩

def slab (T L C : ℝ) (i : Wall) (x : Vec) :=
  (∀ j, coord j (logs x) ∈ Icc 0 (32*T)) ∧ |coord i (logs x)-L| ≤ 36*C

def pair (T L C a : ℝ) (i j : Wall) :=
  {x : Vec | slab T L C i x ∧ j ≠ i ∧ coord j (logs x) ≤ 2*a*T ∧ |x 3| ≤ π}

def arc (T L C a K : ℝ) (i : Wall) (p : ℝ) :=
  {x : Vec | slab T L C i x ∧ |x 3-p| ≤ K*C*a}

def sides : Finset Wall := {.frame1,.frame3,.curvature}

theorem mem_sides (i : Wall) : i ∈ sides := by cases i <;> simp [sides]

def target (T L C a K : ℝ) (Z : Finset ℝ) :=
  ⋃ i ∈ sides, ((⋃ j ∈ sides, pair T L C a i j) ∪ ⋃ p ∈ Z, arc T L C a K i p)

private def lower (L C : ℝ) (i j : Wall) :=
  if j = i then L-36*C else 0

private def upper (L C : ℝ) (i : Wall) (h : Wall → ℝ) (j : Wall) :=
  if j = i then L+36*C else h j

private def rect (L C : ℝ) (i : Wall) (h : Wall → ℝ) (p r : ℝ) :=
  Icc (![lower L C i .frame1,lower L C i .frame3,lower L C i .curvature,p-r] : Vec)
    ![upper L C i h .frame1,upper L C i h .frame3,upper L C i h .curvature,p+r]

private def width (C : ℝ) (i : Wall) (h : Wall → ℝ) (j : Wall) :=
  if j = i then 72*C else h j

variable {T L C a K p r : ℝ} {i j : Wall} {h : Wall → ℝ} {x : Vec}

private theorem rect_mem (hs : slab T L C i x) (hh : ∀ j, j ≠ i → coord j (logs x) ≤ h j)
    (hp : |x 3-p| ≤ r) : x ∈ rect L C i h p r := by
  have hw (j : Wall) : coord j (logs x) ∈ Icc (lower L C i j) (upper L C i h j) := by
    unfold lower upper
    by_cases hj : j = i
    · rw [ite_eq_left hj,ite_eq_left hj,hj]
      obtain ⟨hl,hu⟩ := abs_le.mp hs.2
      exact ⟨by linarith,by linarith⟩
    · rw [ite_eq_right hj,ite_eq_right hj]
      exact ⟨(hs.1 j).1,hh j hj⟩
  rw [abs_le] at hp
  constructor
  · intro j
    fin_cases j
    · exact (hw .frame1).1
    · exact (hw .frame3).1
    · exact (hw .curvature).1
    · exact show p-r ≤ x 3 by linarith
  · intro j
    fin_cases j
    · exact (hw .frame1).2
    · exact (hw .frame3).2
    · exact (hw .curvature).2
    · exact show x 3 ≤ p+r by linarith

private theorem rect_volume (L : ℝ) (i : Wall) (p : ℝ)
    (hC : 0 ≤ C) (hh : ∀ j, 0 ≤ h j) :
    volume (rect L C i h p r) = ENNReal.ofReal
      (width C i h .frame1 * width C i h .frame3 * width C i h .curvature * (2*r)) := by
  have hw (j : Wall) : 0 ≤ width C i h j := by
    unfold width
    split
    · positivity
    · exact hh j
  have he (j : Wall) : upper L C i h j - lower L C i j = width C i h j := by
    unfold upper lower width
    split <;> ring
  rw [rect,Real.volume_Icc_pi,Fin.prod_univ_four]
  dsimp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  change ENNReal.ofReal (upper L C i h .frame1 - lower L C i .frame1) *
      ENNReal.ofReal (upper L C i h .frame3 - lower L C i .frame3) *
      ENNReal.ofReal (upper L C i h .curvature - lower L C i .curvature) *
      ENNReal.ofReal (p+r-(p-r)) = _
  rw [he,he,he,show p+r-(p-r) = 2*r by ring,←ENNReal.ofReal_mul (hw _),
    ←ENNReal.ofReal_mul (mul_nonneg (hw _) (hw _)),
    ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _))]

theorem volume_pair (hT : 0 < T) (hC : 0 < C) (ha : 0 < a) (L : ℝ) (i j : Wall) :
    volume (pair T L C a i j) ≤ ENNReal.ofReal (9216*C*π*a*T^2) := by
  by_cases hj : j = i
  · have he : pair T L C a i j = ∅ := eq_empty_of_forall_notMem fun _ h => h.2.1 hj
    rw [he,measure_empty]
    exact bot_le
  let f (k : Wall) := if k = j then 2*a*T else 32*T
  have hh (k : Wall) : 0 ≤ f k := by unfold f; split <;> positivity
  have hs : pair T L C a i j ⊆ rect L C i f 0 π := by
    rintro x ⟨hs,_,hb,hp⟩
    refine rect_mem hs (fun k _ => ?_) (by rwa [sub_zero])
    unfold f
    split
    next hk => rw [hk]; exact hb
    next => exact (hs.1 k).2
  apply (measure_mono hs).trans_eq
  rw [rect_volume L i 0 hC.le hh]
  congr 1
  cases i <;> cases j <;> simp [width,f] at hj ⊢ <;> ring

theorem volume_arc (hT : 0 < T) (hC : 0 < C) (a K : ℝ)
    (L : ℝ) (i : Wall) (p : ℝ) :
    volume (arc T L C a K i p) ≤ ENNReal.ofReal (147456*K*C^2*a*T^2) := by
  have hs : arc T L C a K i p ⊆ rect L C i (fun _ => 32*T) p (K*C*a) :=
    fun _ h => rect_mem h.1 (fun k _ => (h.1.1 k).2) h.2
  apply (measure_mono hs).trans_eq
  rw [rect_volume L i p hC.le (fun _ => by positivity)]
  congr 1
  cases i <;> simp [width] <;> ring


private theorem finite_cover {ι : Type*} (S : Finset ι) (V : ι → Set Vec) {M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ i, volume (V i) ≤ ENNReal.ofReal M) :
    volume (⋃ i ∈ S, V i) ≤ ENNReal.ofReal (S.card*M) := by
  apply (measure_biUnion_finset_le _ _).trans
  apply (Finset.sum_le_sum (fun i (_ : i ∈ S) => hV i)).trans_eq
  rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => hM),Finset.sum_const,nsmul_eq_mul]

def coeff (C K : ℝ) (Z : Finset ℝ) : ℝ :=
  sides.card * (sides.card * (9216*C*π) + Z.card * (147456*K*C^2))

theorem coeff_pos (hC : 0 < C) (hK : 0 < K) (Z : Finset ℝ) : 0 < coeff C K Z := by
  have hn := Finset.card_pos.mpr (show sides.Nonempty from ⟨.frame1,mem_sides _⟩)
  unfold coeff
  positivity

theorem volume_target (hT : 0 < T) (hC : 0 < C) (ha : 0 < a) (hK : 0 < K)
    (L : ℝ) (Z : Finset ℝ) :
    volume (target T L C a K Z) ≤ ENNReal.ofReal (coeff C K Z * a * T^2) := by
  let B i := (⋃ j ∈ sides, pair T L C a i j) ∪ ⋃ p ∈ Z, arc T L C a K i p
  have hb (i : Wall) : volume (B i) ≤ ENNReal.ofReal
      (sides.card * (9216*C*π*a*T^2) + Z.card * (147456*K*C^2*a*T^2)) := by
    refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add (finite_cover _ _ (by positivity) (volume_pair hT hC ha L i))
      (finite_cover _ _ (by positivity) (volume_arc hT hC a K L i))
  refine (finite_cover sides B (by positivity) hb).trans_eq ?_
  unfold coeff
  congr 1
  ring

def gridSet (T L C a K : ℝ) (Z : Finset ℝ) :=
  {x : Vec | x ∈ positiveData ∧ 1 ≤ vv (stateOf x)} ∩
    LogVol.signedScaled 1 ⁻¹' target T L C a K Z

theorem grid_volume (hT : 0 < T) (hC : 0 < C) (ha : 0 < a) (hK : 0 < K)
    (L : ℝ) (Z : Finset ℝ) :
    μ (gridSet T L C a K Z) ≤ ENNReal.ofReal ((4*√3*coeff C K Z) * a * T^2) := by
  apply (signed_volume zero_lt_one _).trans
  apply (mul_le_mul_right (volume_target hT hC ha hK L Z) _).trans_eq
  rw [←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Bianchi32.Occ.Hit
