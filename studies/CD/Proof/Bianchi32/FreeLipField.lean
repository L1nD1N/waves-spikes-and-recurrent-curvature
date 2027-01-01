module
public import Bianchi32.FreeMotion

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Sector)
open scoped Topology

/-! Lipschitz bounds for the small terms on the *whole* free region.
The two states need not lie on a common sign sheet. -/

variable {L D : ℝ} {q p : State}

structure Close (D : ℝ) (q p : State) : Prop where
  pos : ∀ i, |coord i (walls q) - coord i (walls p)| ≤ D
  dir : ∀ i, |coord i (vel q) - coord i (vel p)| ≤ D

theorem Close.nonneg (hc : Close D q p) : 0 ≤ D :=
  (abs_nonneg _).trans (hc.pos .frame1)

theorem product_error {a b c d x y A B : ℝ}
    (hac : |a-c| ≤ x) (hbd : |b-d| ≤ y) (ha : |a| ≤ A) (hd : |d| ≤ B) :
    |a*b-c*d| ≤ A*y+x*B := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hbd (abs_nonneg _) ((abs_nonneg _).trans ha)
  · rw [abs_mul]
    exact mul_le_mul hac hd (abs_nonneg _) ((abs_nonneg _).trans hac)

theorem tiny_le_one (hl : 0 ≤ L) : tiny L ≤ 1 := by
  rw [tiny,Real.exp_le_one_iff]
  linarith

theorem tiny_lip {x y : ℝ} (hx : L ≤ x) (hy : L ≤ y) :
    |tiny x - tiny y| ≤ 2 * tiny L * |x-y| := by
  have hd : ∀ s : ℝ, HasDerivAt tiny (tiny s * -2) s := by
    intro s
    convert! ((hasDerivAt_id' s).const_mul (-2)).exp using 1
    simp [tiny]
  have hc : Continuous tiny :=
    continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt
  have hm : ∀ a b : ℝ, L ≤ a → a < b → |tiny b-tiny a| ≤ 2*tiny L*|b-a| := by
    intro a b ha hab
    obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope tiny (fun s => tiny s * -2) hab
      hc.continuousOn (fun s _ => hd s)
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at he
    rw [←he,abs_mul,abs_mul,abs_of_pos (tiny_pos _),abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right (by linarith [tiny_anti (ha.trans hs.1.le)]) (abs_nonneg _)
  rcases lt_trichotomy x y with h|h|h
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact hm x y hx h
  · subst y; simp
  · exact hm y x hy h

theorem radial_factor (hq : Sector q) :
    |1 - (vel q).m ^ 2/12 - q 2 ^ 2| ≤ 1 := by
  have h := sphere hq.1 hq.2.1
  have hb := Bsq_pos hq.2.1
  simp only [vel,ray,zz,abs_le] at h ⊢
  constructor
  · linarith [sq_nonneg (ss q)]
  · linarith [sq_nonneg (q 0 + 2*q 1),sq_nonneg (q 2)]

theorem small_lip (hL : 0 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) :
    |q 2 ^ 2 - p 2 ^ 2| ≤ 2*tiny L*D ∧
    |Bsq q - Bsq p| ≤ 2*tiny L*D ∧
    |ee q - ee p| ≤ 2*tiny L*D ∧
    |q 5 ^ 2 - p 5 ^ 2| ≤ 4*tiny L*D ∧
    |radial q - radial p| ≤ 5*tiny L*D := by
  have h0 := tiny_pos L
  have he := tiny_le_one hL
  have H (i : Wall) := (tiny_lip (hu i) (hv i)).trans
    (mul_le_mul_of_nonneg_left (hc.pos i) (by positivity))
  obtain ⟨hmq,huq,hvq,haq,hrq⟩ := exact_potentials hq
  obtain ⟨hmp,hup,hvp,hap,hrp⟩ := exact_potentials hp
  have hm : |q 2 ^ 2 - p 2 ^ 2| ≤ 2*tiny L*D := by rw [hmq,hmp]; exact H .frame1
  have hb : |Bsq q-Bsq p| ≤ 2*tiny L*D := by rw [huq,hup]; exact H .frame3
  have hv' : |ee q-ee p| ≤ 2*tiny L*D := by rw [hvq,hvp]; exact H .curvature
  have hB : |Bsq q| ≤ 1 := by
    rw [abs_of_pos (Bsq_pos hq.2.1)]
    exact (small hq hu).2.1.trans he
  have hE : |ee p| ≤ tiny L := by
    rw [abs_of_nonneg (small hp hv).2.2.2.1]
    exact (small hp hv).2.2.1
  refine ⟨hm,hb,hv',?_,?_⟩
  · rw [haq,hap]
    have h := product_error hb hv' hB (hE.trans he)
    linarith only [h]
  · have hs : |(vel q).m ^ 2 - (vel p).m ^ 2| ≤ 12*D := by
      have h := product_error (hc.dir .frame1) (hc.dir .frame1)
        (vel_bound hq .frame1) (vel_bound hp .frame1)
      simp only [coord] at h
      rw [sq,sq]
      linarith only [h]
    have hf : |(1-(vel q).m^2/12-q 2^2) - (1-(vel p).m^2/12-p 2^2)| ≤ 3*D := by
      rw [abs_le]
      have h1 := abs_le.mp hs
      have h2 := abs_le.mp hm
      constructor <;> linarith only [h1,h2,mul_le_of_le_one_left hc.nonneg he]
    rw [hrq,hrp]
    have h := product_error hf hv' (radial_factor hq) hE
    linarith only [h]

theorem drift_lip (hL : 0 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) (i : Wall) :
    |coord i (drift q) - coord i (drift p)| ≤ 14*tiny L*D := by
  obtain ⟨_,_,he,_,hr⟩ := small_lip hL hq hp hu hv hc
  rw [abs_le] at he hr ⊢
  cases i <;> simp only [coord,drift] <;> constructor <;> linarith only [he,hr]

theorem accel_lip (hL : 0 ≤ L) (hq : Sector q) (hp : Sector p)
    (hu : Above L (walls q)) (hv : Above L (walls p)) (hc : Close D q p) (i : Wall) :
    |coord i (accel q) - coord i (accel p)| ≤ 170*tiny L*D := by
  obtain ⟨hm,hb,_,ha,hr⟩ := small_lip hL hq hp hu hv hc
  have hr' : |radial q| ≤ tiny L := by
    obtain ⟨_,_,he,_,hr0,hr1,_⟩ := small hq hu
    rw [abs_of_nonneg hr0]
    exact hr1.trans he
  have hf := product_error hr (hc.dir i) hr' (vel_bound hp i)
  rw [abs_le] at hm hb ha hr hf ⊢
  cases i <;> simp only [coord,accel] at hf ⊢ <;> constructor <;>
    linarith only [hm,hb,ha,hr,hf]

end Bianchi32.Free
