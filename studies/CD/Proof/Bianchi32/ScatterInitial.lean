module
public import Bianchi32.ScatterCriteria

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector)
open scoped Topology

/-! Initial pair estimates keep separate the variation V of the physical
velocities and the total variation D, which also includes the two passive
logarithms. The latter is discounted by the cut potential. -/

structure Pair (d e : Data) (D V : ℝ) : Prop where
  close : Close D (pt d 0) (pt e 0)
  dir : ∀ j, |coord j (vel (pt d 0))-coord j (vel (pt e 0))| ≤ V
  le : V ≤ D

def budget (L D V : ℝ) := V + tiny L * D

variable {i : Wall} {d e : Data} {L H M B D V t : ℝ}

namespace Pair
variable (h : Pair d e D V)
include h

theorem D0 : 0 ≤ D := h.close.nonneg
theorem V0 : 0 ≤ V := (abs_nonneg _).trans (h.dir .frame1)
theorem remote (L : ℝ) : tiny L*D ≤ budget L D V := le_add_of_nonneg_left h.V0
theorem vel (L : ℝ) : V ≤ budget L D V := le_add_of_nonneg_right (mul_nonneg (tiny_pos _).le h.D0)
theorem pos (L : ℝ) : 0 ≤ budget L D V := h.V0.trans (h.vel _)
theorem upper (hL : 0 ≤ L) : budget L D V ≤ 2*D := by
  unfold budget
  linarith only [h.le,mul_le_of_le_one_left h.D0 (tiny_le_one hL)]

theorem remote_est {x y : ℝ} (hl : 0 ≤ L) (hh : tiny H ≤ tiny L)
    (he : Est D (2*tiny H) x y) : Est (budget L D V) 2 x y := by
  have ht := tiny_le_one hl
  exact he.change (by linarith only [hh,ht]) (by
    linarith only [h.remote L,mul_le_mul_of_nonneg_right hh h.D0])

theorem scale_est {x y A : ℝ} (hl : 0 ≤ L) (he : Est (budget L D V) A x y) :
    Est D (2*A) x y :=
  he.change (by linarith only [he.nonneg])
    (by linarith only [mul_le_mul_of_nonneg_left (h.upper hl) he.nonneg])

end Pair

namespace Window
variable (w : Window d i L H M B) (v : Window e i L H M B) (h : Pair d e D V)
include w v h

theorem factor_est :
    Est (budget L D V) 40000 (factor i (pt d 0)) (factor i (pt e 0)) := by
  have hd := h.pos L
  have hh : Est (budget L D V) 40000 12 12 := (Est.const hd 12).mono hd (by norm_num)
  cases i with
  | frame1 | frame3 => exact hh
  | curvature =>
    obtain ⟨hr,hb,_⟩ := remote_curve (sector d 0) (sector e 0) (w.distant_at w.start)
      (v.distant_at v.start) h.close
    have hr' := h.remote_est w.level w.toScale.floor_le hr
    have hb' := h.remote_est w.level w.toScale.floor_le hb
    have hm : Est (budget L D V) 6 (vel (pt d 0)).m (vel (pt e 0)).m :=
      ⟨vel_bound (sector d 0) .frame1,vel_bound (sector e 0) .frame1,
        (h.dir .frame1).trans (by linarith only [hd,h.vel L])⟩
    have hx := (velocity_coords h.V0 (sector d 0) (sector e 0) h.dir).1
    have hw := (inverse_est (sector d 0) (sector e 0) hx h.V0).enlarge (h.vel L)
    have hs : Est (budget L D V) 20 (radius (pt d 0)) (radius (pt e 0)) := by
      rw [radius_formula (sector d 0),radius_formula (sector e 0)]
      simp only [div_eq_inv_mul]
      exact ((((Est.const hd 1).sub (hm.sq.scale (12:ℝ)⁻¹)).sub hr').sub hb').mono hd (by norm_num)
    exact ((hs.scale 12).mul hw.sq).mono hd (by norm_num)

theorem initial_k :
    Est (budget L D V) (100000*B) (k i (pt d 0)) (k i (pt e 0)) := by
  have hd := h.pos L
  have hf := (scalar_est i h.V0 (sector d 0) (sector e 0) h.dir).2.1.enlarge (h.vel L)
  have hn : Est (budget L D V) 40000 (N i (pt d 0)) (N i (pt e 0)) := by
    rw [potential i (sector d 0),potential i (sector e 0),w.active,v.active,
      mul_comm (factor i (pt d 0)),mul_comm (factor i (pt e 0))]
    exact ((w.factor_est v h).scale (tiny L)).mono hd
      (by rw [abs_of_pos (tiny_pos _)]; linarith only [tiny_le_one w.level])
  have hg : Est (budget L D V) 100000 (g i (pt d 0)) (g i (pt e 0)) :=
    (hf.sq.add hn).mono hd (by norm_num)
  exact hg.root w.toScale.pos
    ((by norm_num : (1:ℝ) ≤ 2).trans (w.k_lower w.start))
    ((by norm_num : (1:ℝ) ≤ 2).trans (v.k_lower v.start))
    ((k_bounds i (sector d 0)).2.trans (by linarith only [w.inverse]))
    ((k_bounds i (sector e 0)).2.trans (by linarith only [w.inverse])) le_rfl hd

theorem initial_denom :
    Est (budget L D V) (110000*B)
      (k i (pt d 0)-f i (pt d 0)) (k i (pt e 0)-f i (pt e 0)) := by
  have hf := (scalar_est i h.V0 (sector d 0) (sector e 0) h.dir).2.1.enlarge (h.vel L)
  exact ((w.initial_k v h).sub hf).mono (h.pos L) (by linarith only [w.inverse])

omit v h in
theorem initial_lower : 1 ≤ B*(k i (pt d 0)-f i (pt d 0)) := by
  linarith only [w.incident,w.k_lower w.start]

theorem initial_log :
    |logN i (pt d 0)-logN i (pt e 0)| ≤ 60000*B^2*budget L D V := by
  have hp := w.toScale.pos
  have he := (log_lip (by positivity) (w.factor_lower w.start) (v.factor_lower v.start)).trans
    (mul_le_mul_of_nonneg_left (w.factor_est v h).lip (by positivity))
  rw [logN_factor (sector d 0) (w.factor_strict w.start),
    logN_factor (sector e 0) (v.factor_strict v.start),w.active,v.active,abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem initial_phase_lip :
    |phase i (pt d 0)-phase i (pt e 0)| ≤ 170000*B^2*budget L D V := by
  have he := (log_lip w.toScale.pos w.initial_lower v.initial_lower).trans
    (mul_le_mul_of_nonneg_left (w.initial_denom v h).lip w.toScale.pos.le)
  rw [w.initial_phase,v.initial_phase,abs_le]
  constructor <;> linarith only [abs_le.mp he,abs_le.mp (w.initial_log v h)]

theorem incident_error :
    Est D (20000000000*B^3*tiny L)
      (k i (pt d 0)+f i (pt d 0)) (k i (pt e 0)+f i (pt e 0)) := by
  have hd := h.pos L
  have hinv := (w.initial_denom v h).inv w.toScale.pos w.initial_lower v.initial_lower
    (C := 110000*B^3)
    (by linarith only [w.inverse,pow_le_pow_right₀ w.inverse (show 1 ≤ 3 by decide)])
    (by ring_nf; exact le_rfl) hd
  have hv := h.scale_est w.level (((w.factor_est v h).mul hinv).scale (tiny L))
  have he {d : Data} (u : Window d i L H M B) :
      k i (pt d 0)+f i (pt d 0) = tiny L *
        (factor i (pt d 0)*(k i (pt d 0)-f i (pt d 0))⁻¹) := by
    have hp := sub_pos.mpr (u.incident_neg.trans (u.k_pos u.start))
    have hh := k_sq i (sector d 0)
    rw [g,potential i (sector d 0),u.active] at hh
    rw [←mul_assoc,←div_eq_mul_inv,eq_div_iff hp.ne']
    linarith only [hh]
  rw [he w,he v]
  refine hv.mono h.D0 ?_
  rw [abs_of_pos (tiny_pos L)]
  linarith only [mul_nonneg (pow_nonneg w.toScale.pos.le 3) (tiny_pos L).le]

end Window
end Bianchi32.Scatter
