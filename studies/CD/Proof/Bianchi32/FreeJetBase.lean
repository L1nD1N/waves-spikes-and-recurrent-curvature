module
public import Bianchi32.QuantJet
public import Bianchi32.FreeRates

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! Bounds converting the physical velocity and its derivative to the exact
unit direction and its angular derivative. The small error multiplying the
physical derivative is absorbed before using the scale-sharp estimates. -/

variable {f : ℝ → Data} {x A C : ℝ} {τ : ℝ → ℝ} {a : Free.Face} {c s : ℝ}

theorem shift_pos (f : ℝ → Data) (τ : ℝ → ℝ) (i : Wall) :
    Free.position (shift f τ) 0 i = Free.position f τ i := by
  funext y
  simp only [Free.position,shift,Pi.zero_apply,run_advance,add_zero]

theorem shift_vel (f : ℝ → Data) (τ : ℝ → ℝ) (i : Wall) :
    Free.velocity (shift f τ) 0 i = Free.velocity f τ i := by
  funext y
  simp only [Free.velocity,shift,Pi.zero_apply,run_advance,add_zero]

theorem jet_V (f : ℝ → Data) (x : ℝ) (i : Wall) :
    coord i (jet f x).V = (jet f x).a * coord i (rot (jet f x).P) := by
  cases i <;> rfl

theorem shift_Y (f : ℝ → Data) (τ : ℝ → ℝ) (x : ℝ) (i : Wall) :
    coord i (jet (shift f τ) x).Y = Free.position f τ i x :=
  congrFun (shift_pos f τ i) x

theorem shift_U (f : ℝ → Data) (τ : ℝ → ℝ) (x : ℝ) (i : Wall) :
    coord i (jet (shift f τ) x).U = deriv (Free.position f τ i) x := by
  rw [jet_pos,shift_pos]

variable (p : Plan)

theorem Plan.free_level : 10 ≤ p.w/2 := by linarith only [p.big]

theorem Plan.coeff_tiny (hC : C ≤ p.T^12) :
    C * (10^6 * Free.tiny (p.w/2)) ≤ 1 := by
  rw [← mul_assoc]
  apply p.decay
  rw [mul_comm C]
  exact (mul_le_mul_of_nonneg_left hC (by norm_num : (0:ℝ) ≤ 10^6)).trans
    (mul_le p.T1 (by linarith only [p.huge]) (by decide))

theorem Plan.coeff_err (hC : C ≤ p.T^20) : C * p.scale.err ≤ 1 :=
  (mul_le_mul_of_nonneg_right hC p.scale.err_pos.le).trans p.rapid

theorem Plan.norm_small : 10^6 * Free.tiny (p.w/2) ≤ 1/2 := by
  linarith only [p.coeff_tiny ((show 2 ≤ p.T by linarith only [p.huge]).trans
    (single p.T1 (by decide)))]

theorem jet_V_error (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y) (i : Wall) :
    |deriv (Free.velocity f 0 i) x - coord i (jet f x).V| ≤
      10^6 * Free.tiny (p.w/2) * Free.initialNorm f x := by
  rw [jet_V]
  exact Free.alpha_error p.free_level hf hut i

theorem jet_P_error (hut : Free.Above (p.w/2) (jet f x).Y) (i : Wall) :
    |coord i (jet f x).P - Free.velocity f 0 i x| ≤ 10^6 * Free.tiny (p.w/2) :=
  Free.unitVel_error p.free_level (Free.sector (f x) 0) hut i

theorem jet_unit (hut : Free.Above (p.w/2) (jet f x).Y) : unit (jet f x).P :=
  Free.unitVel_unit p.free_level (Free.sector (f x) 0) hut

theorem jet_P_limit (hut : Free.Above (p.w/2) (jet f x).Y) : limW (jet f x).P 7 := by
  intro i
  have hh := abs_le.mp (jet_P_error p hut i)
  have hv : |Free.velocity f 0 i x| ≤ 6 := Free.vel_bound (Free.sector (f x) 0) i
  rw [abs_le] at hv ⊢
  constructor <;> linarith only [hv,hh,p.norm_small]

theorem jet_V_limit (hut : Free.Above (p.w/2) (jet f x).Y) (ha : |(jet f x).a| ≤ A) :
    limW (jet f x).V (21*A) := by
  intro i
  have hp := jet_P_limit p hut
  have hr : |coord i (rot (jet f x).P)| ≤ 21 := by
    have hm := abs_le.mp (hp .frame1)
    have hu := abs_le.mp (hp .frame3)
    rw [abs_le]
    cases i <;> simp only [coord,rot] at hm hu ⊢ <;> constructor <;> linarith only [hm,hu]
  rw [jet_V,abs_mul,mul_comm (21:ℝ)]
  exact mul_le_mul ha hr (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem jet_initial (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y)
    (hA : 0 < A) (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50 * p.T * A)) :
    Free.initialNorm f x ≤ p.x^51*p.T*A := by
  have ht := p.T0
  have hx := p.x0
  have hn := Free.initialNorm_nonneg f x
  have hu : 21 ≤ p.x^50 * p.T :=
    (show 21 ≤ p.x by linarith only [p.large]).trans ((single p.x1 (by decide)).trans
      (le_mul_of_one_le_right (by positivity) p.T1))
  have hn' : Free.initialNorm f x ≤ p.x^50*p.T*A + (1/2)*Free.initialNorm f x := by
    refine Free.initialNorm_le (fun i => ?_) (fun i => ?_)
    · rw [← jet_pos]
      exact (hU i).trans (le_add_of_nonneg_right (by positivity))
    · have he := abs_le.mp (jet_V_error p hf hut i)
      have hv := abs_le.mp (jet_V_limit p hut ha i)
      rw [abs_le]
      constructor <;> linarith only [he,hv,mul_le_mul_of_nonneg_right p.norm_small hn,
        mul_le_mul_of_nonneg_right hu hA.le]
  have hb : 2*p.x^50 ≤ p.x^51 := mul_le p.x1 p.x2 (by decide)
  linarith only [hn',mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb ht.le) hA.le]

theorem jet_velocity (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y)
    (hA : 0 < A) (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50 * p.T * A)) (i : Wall) :
    |deriv (Free.velocity f 0 i) x| ≤ 100*A := by
  have hn := jet_initial p hf hut hA ha hU
  have he := abs_le.mp (jet_V_error p hf hut i)
  have hv := abs_le.mp (jet_V_limit p hut ha i)
  have ht := p.T0
  have hc : p.x^51*p.T ≤ p.T^12 := by
    refine (mul_le_mul_of_nonneg_right (p.xp (by decide)) ht.le).trans ?_
    rw [← sq]
    exact power p.T1 (by decide)
  have hz : 0 ≤ 10^6 * Free.tiny (p.w/2) := mul_nonneg (by norm_num) (Free.tiny_pos _).le
  rw [abs_le]
  constructor <;> linarith only [he,hv,hA,mul_le_mul_of_nonneg_left hn hz,
    mul_le_mul_of_nonneg_right (p.coeff_tiny hc) hA.le]

theorem jet_scaled (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y)
    (hA : 0 < A) (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50 * p.T * A)) :
    Free.scaledNorm p.scale f x ≤ p.x^50*A := by
  refine Free.scaledNorm_le (fun i => ?_) (fun i => ?_)
  · rw [← jet_pos]
    change _ ≤ 2*p.T*(p.x^50*A)
    exact (hU i).trans (by linarith only [abs_nonneg (coord i (jet f x).U),hU i])
  · exact (jet_velocity p hf hut hA ha hU i).trans
      (mul_le_mul_of_nonneg_right ((show 100 ≤ p.x by linarith only [p.large]).trans
        (single p.x1 (by decide))) hA.le)

end Bianchi32.Quant
