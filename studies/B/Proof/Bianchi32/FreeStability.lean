module
public import Bianchi32.FreeLipField

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Pairwise estimates during a free flight. First prove bounds proportional
to the maximum observed separation. A compact maximum argument then absorbs
the small term, retaining polynomial dependence on flight duration. -/

variable {d e : Data} {L D K t s : ℝ}

def maxGap (A B : W) : ℝ := max |A.m-B.m| (max |A.u-B.u| |A.v-B.v|)

def gap (q p : State) : ℝ := max (maxGap (walls q) (walls p)) (maxGap (vel q) (vel p))

def Together (d e : Data) (t K : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, Close K (orbit d.val s) (orbit e.val s)

def loss (L t : ℝ) : ℝ := 200 * tiny L * (1+t)^2

def posErr (d : Data) (s : ℝ) (i : Wall) :=
  coord i (walls (orbit d.val s)) - coord i (prediction d s)

def dirErr (d : Data) (s : ℝ) (i : Wall) :=
  coord i (vel (orbit d.val s)) - coord i (vel (orbit d.val 0))

structure ErrClose (d e : Data) (s t K : ℝ) : Prop where
  pos : ∀ i, |posErr d s i - posErr e t i| ≤ K
  dir : ∀ i, |dirErr d s i - dirErr e t i| ≤ K

theorem maxGap_le {A B : W} : maxGap A B ≤ D ↔ ∀ i, |coord i A - coord i B| ≤ D := by
  simp only [maxGap,max_le_iff]
  constructor
  · intro h i
    cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact ⟨h .frame1,h .frame3,h .curvature⟩

theorem gap_le {q p : State} : gap q p ≤ D ↔ Close D q p := by
  rw [gap,max_le_iff,maxGap_le,maxGap_le]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem gap_nonneg (q p : State) : 0 ≤ gap q p := (gap_le.mp le_rfl).nonneg

theorem vel_cont (i : Wall) (d : Data) : Continuous (fun t => coord i (vel (orbit d.val t))) :=
  continuous_iff_continuousAt.mpr fun t => (vel_deriv i d t).continuousAt

theorem gap_cont (d e : Data) :
    Continuous (fun t => gap (orbit d.val t) (orbit e.val t)) := by
  have hw (i : Wall) := ((wall_cont i d).sub (wall_cont i e)).abs
  have hv (i : Wall) := ((vel_cont i d).sub (vel_cont i e)).abs
  exact ((hw .frame1).max ((hw .frame3).max (hw .curvature))).max
    ((hv .frame1).max ((hv .frame3).max (hv .curvature)))

theorem Together.mono (h : Together d e t K) (hst : s ≤ t) :
    Together d e s K := fun _ hu => h _ ⟨hu.1,hu.2.trans hst⟩

theorem Together.nonneg (h : Together d e t K) (ht : 0 ≤ t) : 0 ≤ K :=
  (h 0 ⟨le_rfl,ht⟩).nonneg

theorem loss_mono (L : ℝ) (hs : 0 ≤ s) (ht : s ≤ t) : loss L s ≤ loss L t := by
  apply mul_le_mul_of_nonneg_left
  · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · have := tiny_pos L; positivity

theorem loss_nonneg (L t : ℝ) : 0 ≤ loss L t := by
  have := tiny_pos L
  unfold loss
  positivity

theorem dir_pair (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hu : Within d L t) (hv : Within e L t) (hc : Together d e t K) (i : Wall) :
    |dirErr d t i - dirErr e t i| ≤ 170*tiny L*K*t := by
  have h := scalar_error (fun s => (vel_deriv i d s).sub (vel_deriv i e s)) ht
    (c := 170*tiny L*K) (fun s hs =>
      accel_lip hL (sector d s) (sector e s) (hu s hs) (hv s hs) (hc s hs) i)
  simp only [Pi.sub_apply] at h
  unfold dirErr
  rwa [sub_sub_sub_comm]

theorem posErr_deriv (i : Wall) (d : Data) (s : ℝ) :
    HasDerivAt (fun t => posErr d t i)
      (dirErr d s i + coord i (drift (orbit d.val s))) s := by
  have h := (wall_deriv i d s).sub
    (((hasDerivAt_id' s).mul_const (coord i (vel (orbit d.val 0)))).const_add
        (coord i (walls (orbit d.val 0))))
  convert! h using 1
  · funext t; simp only [posErr,predict,Pi.sub_apply]
  · unfold dirErr; ring

theorem pos_pair (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hu : Within d L t) (hv : Within e L t) (hc : Together d e t K) (i : Wall) :
    |posErr d t i - posErr e t i| ≤ (170*tiny L*K*t + 14*tiny L*K)*t := by
  have hp := tiny_pos L
  have hk := hc.nonneg ht
  have h := scalar_error (fun s => (posErr_deriv i d s).sub (posErr_deriv i e s)) ht
    (c := 170*tiny L*K*t+14*tiny L*K) (by
      intro s hs
      rw [add_sub_add_comm]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (dir_pair hL hs.1 (hu.mono hs.2) (hv.mono hs.2) (hc.mono hs.2) i).trans
          (mul_le_mul_of_nonneg_left hs.2 (by positivity))
      · exact drift_lip hL (sector d s) (sector e s) (hu s hs) (hv s hs) (hc s hs) i)
  have he (d : Data) : posErr d 0 i = 0 := by simp [posErr,predict]
  simpa only [Pi.sub_apply,he,sub_zero] using h

theorem pair (hL : 0 ≤ L) (ht : 0 ≤ t)
    (hu : Within d L t) (hv : Within e L t) (hc : Together d e t K) :
    ErrClose d e t t (loss L t * K) := by
  have hk := hc.nonneg ht
  have h0 := mul_nonneg (tiny_pos L).le hk
  have h1 := mul_nonneg h0 ht
  have h2 := mul_nonneg h0 (sq_nonneg t)
  constructor
  · intro i
    refine (pos_pair hL ht hu hv hc i).trans ?_
    unfold loss
    linarith only [h0,h1,h2]
  · intro i
    refine (dir_pair hL ht hu hv hc i).trans ?_
    unfold loss
    linarith only [h0,h1,h2]

theorem ErrClose.mono {K' : ℝ} (h : ErrClose d e s t K) (hk : K ≤ K') :
    ErrClose d e s t K' :=
  ⟨fun i => (h.pos i).trans hk, fun i => (h.dir i).trans hk⟩

theorem ErrClose.close (ht : 0 ≤ t) (h0 : Close D (orbit d.val 0) (orbit e.val 0))
    (h : ErrClose d e t t K) : Close ((1+t)*D+K) (orbit d.val t) (orbit e.val t) := by
  constructor
  · intro i
    have h1 := abs_le.mp (h0.pos i)
    have h2 := abs_le.mp (h0.dir i)
    have h3 := abs_le.mp (h.pos i)
    simp only [posErr,predict] at h3
    rw [abs_le]
    constructor <;> linarith only [h1,h3,mul_le_mul_of_nonneg_left h2.1 ht,
      mul_le_mul_of_nonneg_left h2.2 ht]
  · intro i
    have h1 := abs_le.mp (h0.dir i)
    have h2 := abs_le.mp (h.dir i)
    unfold dirErr at h2
    rw [abs_le]
    constructor <;> linarith only [h1,h2,mul_nonneg ht h0.nonneg]

theorem together (hL : 0 ≤ L) (ht : 0 ≤ t) (hl : loss L t ≤ 1/2)
    (hu : Within d L t) (hv : Within e L t)
    (h0 : Close D (orbit d.val 0) (orbit e.val 0)) :
    Together d e t (2*(1+t)*D) := by
  obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
    (gap_cont d e).continuousOn
  let K := gap (orbit d.val s) (orbit e.val s)
  have hc : Together d e t K := fun _ h => gap_le.mp (hm h)
  have hk : 0 ≤ K := hc.nonneg ht
  have he := pair hL hs.1 (hu.mono hs.2) (hv.mono hs.2) (hc.mono hs.2)
  have hK : K ≤ (1+s)*D + loss L s*K := gap_le.mpr (he.close hs.1 h0)
  have hs' := mul_le_mul_of_nonneg_right ((loss_mono L hs.1 hs.2).trans hl) hk
  have hK' : K ≤ 2*(1+t)*D := by
    linarith only [hK,hs',mul_le_mul_of_nonneg_right hs.2 h0.nonneg]
  intro u hu
  exact gap_le.mp ((gap_le.mpr (hc u hu)).trans hK')

/-- The residual of the true map from the affine map is Lipschitz, with
constant at most 400 exp(-2 L) (1+t)^3 in the physical max coordinates. -/
theorem stability (hL : 0 ≤ L) (ht : 0 ≤ t) (hl : loss L t ≤ 1/2)
    (hu : Within d L t) (hv : Within e L t)
    (h0 : Close D (orbit d.val 0) (orbit e.val 0)) :
    ErrClose d e t t (400*tiny L*(1+t)^3*D) := by
  have h := pair hL ht hu hv (together hL ht hl hu hv h0)
  convert! h using 1
  unfold loss
  ring

end Bianchi32.Free
