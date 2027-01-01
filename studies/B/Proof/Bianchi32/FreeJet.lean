module
public import Bianchi32.FreeJetRates

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport Co
open scoped Topology Real

/-! The exact jet of a free leg is uniformly close to the ideal free jet
at the same time and time derivative. This avoids any change of the
angular parameter at a stopping section. -/

variable {f : ℝ → Data} {x A : ℝ} {τ : ℝ → ℝ} {a : Free.Face} {c s : ℝ}

theorem flight_component (e : Jet) (t r : ℝ) (i : Wall) :
    coord i (e.flight t r).U = coord i e.U + t * coord i e.V + r * coord i e.P := by
  cases i <;> simp only [Jet.flight,Jet.V,freeU,joint,coord,plus,mulW] <;> ring

variable (p : Plan) (h : Free.Stops f x τ p.scale a c s) (hs : s ≤ p.scale.H)
    (hf : Smooth f x) (hut : Free.Above (p.w/2) (jet f x).Y) (hA : 0 < A)
    (ha : |(jet f x).a| ≤ A) (hU : limW (jet f x).U (p.x^50*p.T*A))

theorem Plan.free_room : 100 ≤ p.w^400 :=
  (show 100 ≤ p.w by linarith only [p.big]).trans (single p.w1 (by decide))

include h hs hut

theorem free_pos (i : Wall) :
    |coord i (jet (shift f τ) x).Y - coord i ((jet f x).flight (τ x) (deriv τ x)).Y| ≤
      p.w^400 := by
  have he : |Free.position f τ i x -
      (coord i (jet f x).Y + τ x * Free.velocity f 0 i x)| ≤ p.scale.err := by
    have hh := (free_physical p h hs i).1
    rw [Free.posErr,Free.predict] at hh
    exact hh
  have hh : |τ x * (coord i (jet f x).P - Free.velocity f 0 i x)| ≤ 10 := by
    rw [abs_mul]
    exact (mul_le_mul (free_time p h hs) ((jet_P_error p hut i).trans p.free_norm)
      (abs_nonneg _) (by have := p.T0; positivity)).trans_eq (by have := p.T0; field_simp)
  rw [shift_Y,Jet.flight,Free.coord_joint]
  rw [abs_le] at hh he ⊢
  constructor <;> linarith only [he,hh,p.free_room,p.scale.err_small]

theorem free_dir (i : Wall) :
    |coord i (jet (shift f τ) x).P - coord i (jet f x).P| ≤ p.w^400 / p.T := by
  have he : |Free.velocity f τ i x - Free.velocity f 0 i x| ≤ p.scale.err :=
    (free_physical p h hs i).2
  have hi := (jet_P_error p hut i).trans p.free_norm
  have hf' := (jet_P_error p (free_end p h) i).trans p.free_norm
  rw [shift_vel] at hf'
  have hu := div_le_div_of_nonneg_right p.free_room p.T0.le
  rw [show (100:ℝ)/p.T = 100*(1/p.T) by ring] at hu
  rw [abs_le] at he hi hf' ⊢
  constructor <;> linarith only [he,hi,hf',hu,p.free_err,one_div_pos.mpr p.T0]

include hf hA ha hU

theorem free_vec (i : Wall) :
    |coord i (jet (shift f τ) x).U - coord i ((jet f x).flight (τ x) (deriv τ x)).U| ≤
      p.w^400 * A := by
  have ht := p.T0
  have he := (free_resid p h hs hf hut hA ha hU i).1
  have hd := (free_clock p h hs hf hut hA ha hU).trans
    (mul_le_mul_of_nonneg_right (p.free_two (by decide)) hA.le)
  have hi := (jet_initial p hf hut hA ha hU).trans
    (mul_le_mul_of_nonneg_right ((p.free_two (by decide)).trans
      (power p.T1 (by decide : 2 ≤ 4))) hA.le)
  have hc : |deriv τ x * (coord i (jet f x).P - Free.velocity f 0 i x)| ≤ A := by
    rw [abs_mul]
    refine (mul_le_mul hd (jet_P_error p hut i) (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right
      (p.coeff_tiny (power p.T1 (by decide : 2 ≤ 12))) hA.le]
  have hv : |τ x * (deriv (Free.velocity f 0 i) x - coord i (jet f x).V)| ≤ 10*A := by
    rw [abs_mul]
    exact (mul_le_mul (free_time p h hs) ((jet_V_error p hf hut i).trans (p.norm_scale hA hi))
      (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  rw [free_coord p h hf,flight_component]
  rw [abs_le] at he hc hv ⊢
  constructor <;> linarith only [he,hc,hv,hA,div_le_self hA.le p.T1,
    mul_le_mul_of_nonneg_right p.free_room hA.le]

theorem free_ang (i : Wall) :
    |coord i (jet (shift f τ) x).V - coord i (jet f x).V| ≤ p.w^400 / p.T * A := by
  have he := (free_resid p h hs hf hut hA ha hU i).2
  rw [←free_tangent p h hf] at he
  have hi := (jet_initial p hf hut hA ha hU).trans
    (mul_le_mul_of_nonneg_right ((p.free_two (by decide)).trans
      (power p.T1 (by decide : 2 ≤ 4))) hA.le)
  have hv := (jet_V_error p hf hut i).trans (p.norm_scale hA hi)
  have ho := (jet_V_error p (free_smooth p h hf) (free_end p h) i).trans
    (p.norm_scale hA (free_output_norm p h hs hf hut hA ha hU))
  have hr := mul_le_mul_of_nonneg_right p.free_room (div_pos hA p.T0).le
  rw [div_mul_eq_mul_div,mul_div_assoc _ A]
  rw [abs_le] at he hv ho ⊢
  constructor <;> linarith only [he,hv,ho,hr,div_pos hA p.T0]

theorem free_approx :
    Approx p A (jet (shift f τ) x) ((jet f x).flight (τ x) (deriv τ x)) :=
  ⟨free_pos p h hs hut,free_dir p h hs hut,free_vec p h hs hf hut hA ha hU,
    free_ang p h hs hf hut hA ha hU⟩

theorem free_step :
    ∃ t r : ℝ, |t| ≤ 10*p.T ∧ |r| ≤ p.x^80*p.T*A ∧
      Approx p A (jet (shift f τ) x) ((jet f x).flight t r) :=
  ⟨τ x,deriv τ x,free_time p h hs,free_clock p h hs hf hut hA ha hU,
    free_approx p h hs hf hut hA ha hU⟩

end Bianchi32.Quant
