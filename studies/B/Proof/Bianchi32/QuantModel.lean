module
public import Bianchi32.QuantError

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! The two exact models give the same one-step control law. -/

variable {p : Plan} {e f : Jet} {i : Wall} {t r s : ℝ} {Y P : W}

theorem limW.mono (h : limW Y t) (ht : t ≤ s) : limW Y s :=
  fun i => (h i).trans ht

theorem limW.reflect (h : limW Y t) (i : Wall) :
    limW (Bianchi32.reflect i Y) (3*t) := by
  have hm : |Y.m| ≤ t := h .frame1
  have hu : |Y.u| ≤ t := h .frame3
  have hv : |Y.v| ≤ t := h .curvature
  intro j
  cases i <;> cases j <;> simp only [coord,Bianchi32.reflect,abs_le] <;> constructor <;>
    linarith only [(abs_le.mp hm).1,(abs_le.mp hm).2,(abs_le.mp hu).1,(abs_le.mp hu).2,
      (abs_le.mp hv).1,(abs_le.mp hv).2]

theorem limW.joint (hy : limW Y s) (hp : limW P t) (a : ℝ) :
    limW (Bianchi32.joint Y P a) (s+|a| * t) := by
  intro i
  rw [show coord i (Bianchi32.joint Y P a) = coord i Y+a*coord i P by cases i <;> rfl]
  refine (abs_add_le _ _).trans (add_le_add (hy i) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)

theorem limW.plus (hy : limW Y s) (hp : limW P t) :
    limW (Co.plus Y P) (s+t) := by
  intro i
  rw [show coord i (Co.plus Y P) = coord i Y+coord i P by cases i <;> rfl]
  exact (abs_add_le _ _).trans (add_le_add (hy i) (hp i))

theorem limW.mul (hy : limW Y s) (a : ℝ) : limW (mulW a Y) (|a| * s) := by
  intro i
  rw [coord_scale,abs_mul]
  exact mul_le_mul_of_nonneg_left (hy i) (abs_nonneg _)

structure Input (p : Plan) (e : Jet) : Prop where
  unit : Co.unit e.P
  size : limW e.Y (200*p.T)
  vec : limW e.U (p.x^50*p.T*|e.a|)
  floor : p.T ≤ p.x^7*e.j
  speed : 0 < |e.a|

namespace Input
variable (h : Input p e)
include h

theorem future : 0 < e.j := floor_pos h.floor


theorem flight_model (ht : |t| ≤ 10*p.T) (hr : |r| ≤ p.x^80*p.T*|e.a|) :
    Model p |e.a| (e.flight t r) := by
  have ht0 := p.T0
  have ha := h.speed
  have hw : 600 ≤ p.w^2 := (show 600 ≤ p.w by linarith only [p.big]).trans
    (single p.w1 (by decide))
  refine ⟨h.unit,(h.size.joint (unit_size h.unit) t).mono ?_,
    ((h.vec.joint (rot_size h.unit) (t*e.a)).plus ((unit_size h.unit).mul r)).mono ?_,
    (by change |e.a| ≤ 3*|e.a|; linarith only [ha]),?_⟩
  · linarith only [ht,mul_le_mul_of_nonneg_right hw ht0.le,ht0]
  · have hh : p.x^50 ≤ p.x^80 := power p.x1 (by decide)
    have hh' : 1 ≤ p.x^80 := one_le_pow₀ p.x1
    have hu : 311*p.x^80 ≤ p.w^100 := (mul_le p.x1
      (by linarith only [p.large] : (311:ℝ) ≤ p.x) (by decide : 80+1 ≤ 100)).trans
        (pow_le_pow_left₀ p.x0.le p.le _)
    rw [abs_mul]
    have hn := mul_pos ht0 ha
    linarith only [hr,mul_le_mul_of_nonneg_right ht ha.le,
      mul_le_mul_of_nonneg_right hh hn.le,mul_le_mul_of_nonneg_right hh' hn.le,
      mul_le_mul_of_nonneg_right hu hn.le]
  · change p.T ≤ p.x^7 * J (joint e.Y e.P t) e.P
    rw [J_free _ _ _ h.unit]
    exact h.floor

theorem flight (ht : |t| ≤ 10*p.T) (hr : |r| ≤ p.x^80*p.T*|e.a|)
    (h' : Approx p |e.a| f (e.flight t r)) (hf : Co.unit f.P) : Move p e f := by
  apply (h'.compare (h.flight_model ht hr) h.speed hf).move h.floor 1 le_rfl
  · simp only [Jet.j,Jet.flight,J_free _ _ _ h.unit,one_mul]
  · simp only [Jet.flight,one_mul]
  · simp only [Jet.b,Jet.u,Jet.v,Jet.flight,eta_free _ _ _ _ _ _ h.unit,
      beta_free _ _ _ _ _ _ h.unit h.future.ne',le_refl]


theorem reflection_model (hi : coord i e.P < 0) : Model p |e.a| (e.bounce i) := by
  obtain ⟨hl,hu⟩ := unit_incident h.unit hi
  have hd : 0 < height (reflect i e.P) := by linarith
  have hw : 600 ≤ p.w^2 := (show 600 ≤ p.w by linarith only [p.big]).trans
    (single p.w1 (by decide))
  refine ⟨unit_refP i _ h.unit hd.ne',(h.size.reflect i).mono ?_,
    (h.vec.reflect i).mono ?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hw p.T0.le]
  · have hh : 3*p.x^50 ≤ p.w^100 := (mul_le p.x1
      (by linarith only [p.large] : (3:ℝ) ≤ p.x) (by decide : 50+1 ≤ 100)).trans
        (pow_le_pow_left₀ p.x0.le p.le _)
    linarith only [mul_le_mul_of_nonneg_right hh (mul_pos p.T0 h.speed).le]
  · change |-e.a / height (reflect i e.P)| ≤ 3*|e.a|
    rw [abs_div,abs_neg,abs_of_pos hd,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_left hl h.speed.le]
  · simp only [Jet.bounce,Jet.j,J_reflect]
    exact h.floor.trans (mul_le_mul_of_nonneg_left (le_div_iff₀ hd |>.mpr
       (mul_le_of_le_one_right h.future.le hu)) (pow_nonneg p.x0.le _))

theorem bounce (hi : coord i e.P < 0) (h' : Approx p |e.a| f (e.bounce i))
    (hf : Co.unit f.P) : Move p e f := by
  obtain ⟨hl,hu⟩ := unit_incident h.unit hi
  have hd : 0 < height (reflect i e.P) := by linarith
  apply (h'.compare (h.reflection_model hi) h.speed hf).move h.floor
    (height (reflect i e.P))⁻¹ ((one_le_inv₀ hd).mpr hu)
  · simp only [Jet.j,Jet.bounce,J_reflect,inv_mul_eq_div]
  · simp only [Jet.bounce,refA,abs_div,abs_neg,abs_of_pos hd,inv_mul_eq_div]
  · simp only [Jet.b,Jet.u,Jet.v,Jet.bounce,eta_reflect i _ _ _ h.future.ne' hd.ne',
      beta_reflect i _ _ _ _ h.unit h.future.ne' hd.ne',abs_mul,abs_neg,abs_of_pos hd]
    exact max_le_max le_rfl (mul_le_of_le_one_left (abs_nonneg _) hu)

end Input
end Bianchi32.Quant

