module
public import Bianchi32.QuantPair
public import Bianchi32.QuantUnits

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Scale invariance of the coframe after accounting for the units of
the angular derivative. The denominators in the estimates are normalized
supports bounded away from zero by a power of x. -/

variable {p : Plan} {A T : ℝ} {e m : Jet}

def Jet.normal (e : Jet) (T A : ℝ) : Jet :=
  ⟨mulW T⁻¹ e.Y, e.P, mulW (T⁻¹*A⁻¹) e.U, A⁻¹*e.a⟩

theorem normal_j (e : Jet) (T A : ℝ) :
    (e.normal T A).j = T⁻¹*e.j := by
  simp only [Jet.normal,Jet.j,J,gram_mulW_left]

theorem normal_V (e : Jet) (T A : ℝ) :
    (e.normal T A).V = mulW A⁻¹ e.V := by
  simp only [Jet.normal,Jet.V,mulW_mulW]

theorem normal_u (e : Jet) (hT : 0 < T) (A : ℝ) :
    (e.normal T A).u = A⁻¹*e.u := by
  simp only [Jet.u,Jet.normal,eta,J,gram_mulW_left,div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

theorem normal_v (e : Jet) (hT : 0 < T) (A : ℝ) :
    (e.normal T A).v = A⁻¹*e.v := by
  have he := normal_u e hT A
  simp only [Jet.u,Jet.normal] at he
  simp only [Jet.v,Jet.normal,beta,transv,back,he,J,gram_mulW_left,gram_mulW_right,
    div_eq_mul_inv,mul_inv,inv_inv]
  field_simp

structure Matched (p : Plan) (m e : Jet) : Prop where
  pos : Duo p 3 m.Y e.Y
  dir : Duo p 2 m.P e.P
  vec : Duo p 101 m.U e.U
  ang : Duo p 2 m.V e.V


private theorem scaled_pair {a b d : ℝ} {n : ℕ} (hd : 0 < d)
    (hu : |a| ≤ p.w^n*d) (he : |b-a| ≤ p.err*d) :
    Pair p (n+1) (d⁻¹*a) (d⁻¹*b) := by
  apply Pair.create
  · rw [abs_mul,abs_of_pos (by positivity : 0 < d⁻¹),inv_mul_eq_div,div_le_iff₀ hd]
    exact hu
  · rw [←mul_sub,abs_mul,abs_sub_comm a b,abs_of_pos (by positivity : 0 < d⁻¹),
      inv_mul_eq_div,div_le_iff₀ hd,mul_assoc]
    exact he.trans (le_mul_of_one_le_left (mul_pos p.ep hd).le (one_le_pow₀ p.w1))

private theorem unscaled_pair {a b : ℝ} {n : ℕ}
    (hu : |a| ≤ p.w^n) (he : |b-a| ≤ p.err) :
    Pair p (n+1) a b := by
  apply Pair.create hu
  rw [abs_sub_comm]
  exact he.trans (le_mul_of_one_le_left p.ep.le (one_le_pow₀ p.w1))

structure Model (p : Plan) (A : ℝ) (m : Jet) : Prop where
  unit : Co.unit m.P
  size : limW m.Y (p.w^2*p.T)
  vec : limW m.U (p.w^100*p.T*A)
  speed : |m.a| ≤ 3*A
  floor : p.T ≤ p.x^7 * m.j

theorem Approx.normal (h : Approx p A e m) (hm : Model p A m) (ha : 0 < A) :
    Matched p (m.normal p.T A) (e.normal p.T A) := by
  have ht := p.T0
  have he : p.err*p.T = p.w^400 := div_mul_cancel₀ _ ht.ne'
  constructor
  · intro i
    simp only [Jet.normal,coord_scale]
    exact scaled_pair ht (hm.size i) (by rw [he]; exact h.pos i)
  · intro i
    exact unscaled_pair (n := 1) ((unit_size hm.unit i).trans (by
      rw [pow_one]; linarith only [p.big])) (h.dir i)
  · intro i
    simp only [Jet.normal,coord_scale,←mul_inv]
    exact scaled_pair (mul_pos ht ha) (by rw [←mul_assoc]; exact hm.vec i)
      (by rw [←mul_assoc,he]; exact h.vec i)
  · intro i
    rw [normal_V,normal_V,coord_scale,coord_scale]
    apply scaled_pair ha _ (h.ang i)
    apply le_trans (V_size hm.unit i)
    change 30*|m.a| ≤ p.w^1*A
    rw [pow_one]
    linarith only [hm.speed,mul_le_mul_of_nonneg_right p.big ha.le,ha]

end Bianchi32.Quant

