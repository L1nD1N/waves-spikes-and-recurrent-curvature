module
public import Bianchi32.ScatterVelocity

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Flight.TrueFrame
open BianchiPast (Sector)
open scoped Topology

/-! Pairwise variation of log-distance increments, including the active
one. The upper bound is linear in the duration M. For equal physical
incident velocities the full bound has a factor exp(-2 L). -/

variable {q p : State} {i : Wall} {d e : Data} {L H M B D V t A : ℝ}

theorem force_pair (hq : Sector q) (hp : Sector p)
    (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) (hb : 1 ≤ B)
    (hrq : i = .curvature → 1 ≤ B^2*radius q)
    (hx : |q 0-p 0| ≤ A) (hz : |q 1-p 1| ≤ A) (ht : tiny H * D ≤ A) :
    |ee q-ee p| ≤ 40*B^2*A ∧ |radial q-radial p| ≤ 40*B^2*A := by
  have ha := (abs_nonneg _).trans hx
  have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ hb (n := 2)) ha
  by_cases hi : i = .curvature
  · subst i
    obtain ⟨hr,hb',ha'⟩ := remote_curve hq hp hu hv hc
    have hm := product_error (velocity_lip hx hz .frame1) (velocity_lip hx hz .frame1)
      (vel_bound hq .frame1) (vel_bound hp .frame1)
    have h1 : |radius q-radius p| ≤ 7*A := by
      simp only [coord] at hm
      rw [radius_formula hq,radius_formula hp,abs_le]
      constructor <;> linarith only [abs_le.mp hm,abs_le.mp hr.lip,abs_le.mp hb'.lip,ht]
    have h2 := product_error hx hx (BianchiPast.coord _ hq.1 0) (BianchiPast.coord _ hp.1 0)
    have hn : |q 4^2-p 4^2| ≤ 8*A := by
      have hh := abs_le.mp h1
      unfold radius at hh
      rw [abs_le]
      constructor <;> linarith only [hh,abs_le.mp h2]
    have he : |ee p| ≤ 1 := by
      rw [(exact_potentials hp).2.2.1,abs_of_pos (tiny_pos _)]
      exact tiny_le_one (floor hp .curvature)
    refine ⟨?_,?_⟩
    · have h3 : radius q * |ee q-ee p| ≤ 15*A := by
        have h4 := mul_le_mul h1 he (abs_nonneg _) (by positivity)
        rw [←abs_mul,mul_one] at h4
        rw [←abs_of_nonneg (radius_bounds hq).1,←abs_mul,abs_le]
        rw [radius_factor hq,radius_factor hp] at hn
        constructor <;> linarith only [abs_le.mp hn,abs_le.mp h4]
      linarith only [hB,ha,mul_le_mul_of_nonneg_left h3 (sq_nonneg B),
        mul_le_mul_of_nonneg_right (hrq rfl) (abs_nonneg (ee q-ee p))]
    · rw [radial,radial,add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith only [hn,ha'.lip,ht,hB,ha])
  · obtain ⟨he,_,hρ,_⟩ := remote_frame hi hq hp hu hv hc
    constructor <;> linarith only [he.lip,hρ.lip,ht,hB,ha]

def displacement (d : Data) (M : ℝ) (j : Wall) :=
  coord j (walls (pt d M)) - coord j (walls (pt d 0))

def positionLip (M B : ℝ) := 10^17 * B^6 * (1+M)

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem rate_lip (ht : t ∈ Icc 0 M) (j : Wall) :
    |(coord j (vel (pt d t))+coord j (Free.drift (pt d t))) -
      (coord j (vel (pt e t))+coord j (Free.drift (pt e t)))| ≤
      10^9*B^3*(budget L D V+profile d e i t) := by
  obtain ⟨hx,hz⟩ := w.xy v h ht
  have ha := (abs_nonneg _).trans hx
  have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ w.inverse (n := 2)) ha
  obtain ⟨he,hρ⟩ := force_pair (sector d t) (sector e t) (w.distant_at ht)
    (v.distant_at ht) (rough h.close t ht) w.inverse (w.radius_lower ht)
    hx hz (w.budget_remote h ht)
  have hv := velocity_lip hx hz j
  have hh : 163*B^2*spaceBudget d e i L B D V t ≤
      10^9*B^3*(budget L D V+profile d e i t) := by
    have h0 := mul_nonneg (sq_nonneg B) ha
    unfold spaceBudget at h0 ⊢
    linarith only [h0]
  refine le_trans ?_ hh
  rw [add_sub_add_comm]
  apply (abs_add_le _ _).trans
  cases j <;> simp only [coord,Free.drift] at hv ⊢ <;>
    rw [add_comm,←le_sub_iff_add_le,abs_le] <;> constructor <;>
      linarith only [hv,hB,abs_le.mp he,abs_le.mp hρ]

theorem displacement_lip (j : Wall) :
    |displacement d M j-displacement e M j| ≤ positionLip M B * budget L D V := by
  have hm := w.toScale.horizon
  have hp := w.toScale.pos
  have hd := h.pos L
  have ha : 0 ≤ phaseLip M B * budget L D V := by unfold phaseLip; positivity
  have hh := profile_estimate (z := fun s => phase i (pt e s)) hm hp.le
    (by positivity : 0 ≤ 10^9 * B^3) ha
    (fun s _ => (Free.wall_deriv j d s).sub (Free.wall_deriv j e s))
    (fun s hs => w.phase_deriv hs) (fun s hs => w.phase_speed hs)
    (fun s hs => w.phase_lip v h hs) (fun s hs => w.rate_lip v h hs j)
  simp only [Pi.sub_apply] at hh
  unfold displacement
  rw [sub_sub_sub_comm]
  refine hh.trans ?_
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.inverse (show 3 ≤ 6 by decide))
    (mul_nonneg hm hd)
  have h2 := mul_nonneg (pow_nonneg hp.le 6) hd
  have h3 := mul_nonneg hm h2
  unfold phaseLip positionLip
  linarith only [h1,h2,h3]

end Window
end Bianchi32.Scatter
