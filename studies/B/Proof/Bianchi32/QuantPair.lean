module
public import Bianchi32.QuantJet
public import Bianchi32.CoIdeal
public import Bianchi32.ScatterPair

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


open Co

/-! Scale bookkeeping for a pair of dimensionless jets. The physical
position is divided by T and the tangent by its angular scale as well.
The same small parameter then controls all four coordinates. -/

def Plan.err (p : Plan) := p.w^400 / p.T

theorem Plan.ep (p : Plan) : 0 < p.err := div_pos (pow_pos p.w0 _) p.T0

theorem Plan.es (p : Plan) : p.err ≤ 1 :=
  (div_le_one p.T0).mpr (p.wp (by decide))

def Pair (p : Plan) (n : ℕ) (u v : ℝ) := Scatter.Est p.err (p.w^n) u v
def Duo (p : Plan) (n : ℕ) (U V : W) := ∀ i, Pair p n (coord i U) (coord i V)

variable {p : Plan} {n m k : ℕ} {u v u' v' : ℝ} {Y Z' P Q : W}

namespace Pair

theorem monotone (h : Pair p n u v) (hn : n ≤ k) : Pair p k u v :=
  Scatter.Est.mono h p.ep.le (power p.w1 hn)

theorem lip (h : Pair p n u v) : |u-v| ≤ p.w^n*p.err := Scatter.Est.lip h

theorem neg (h : Pair p n u v) : Pair p n (-u) (-v) := Scatter.Est.neg h

theorem add (h : Pair p n u v) (g : Pair p m u' v') :
    Pair p (max n m + 1) (u+u') (v+v') :=
  (Scatter.Est.add h g).mono p.ep.le (Quant.add p.w2 le_rfl)

theorem sub (h : Pair p n u v) (g : Pair p m u' v') :
    Pair p (max n m + 1) (u-u') (v-v') :=
  (Scatter.Est.sub h g).mono p.ep.le (Quant.add p.w2 le_rfl)

theorem mul (h : Pair p n u v) (g : Pair p m u' v') :
    Pair p (n+m+1) (u*u') (v*v') := by
  apply (Scatter.Est.mul h g).mono p.ep.le
  rw [mul_assoc,←pow_add]
  exact mul_le p.w1 p.w2 le_rfl

theorem scale (h : Pair p n u v) {a : ℝ} (ha : |a| ≤ 10) :
    Pair p (n+1) (a*u) (a*v) :=
  (Scatter.Est.scale h a).mono p.ep.le (mul_le p.w1 (ha.trans (by linarith only [p.big])) le_rfl)

theorem two (h : Pair p n u v) : Pair p (n+1) (2*u) (2*v) := h.scale (by norm_num)

theorem div (h : Pair p n u v) {a : ℝ} (ha : 1 ≤ a) : Pair p n (u/a) (v/a) := by
  rw [div_eq_inv_mul,div_eq_inv_mul]
  apply (Scatter.Est.scale h _).mono p.ep.le
  exact mul_le_of_le_one_left (pow_nonneg p.w0.le _) (by
    have := zero_lt_one.trans_le ha
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ ha)

theorem inv (h : Pair p n u v)
    (hu : 1 ≤ p.w^k * u) (hv : 1 ≤ p.w^k * v) :
    Pair p (n+k*2) u⁻¹ v⁻¹ := by
  apply Scatter.Est.inv h (pow_pos p.w0 k) hu hv (power p.w1 (by omega)) _ p.ep.le
  rw [←pow_mul,←pow_add]

theorem create (hu : |u| ≤ p.w^n) (hd : |u-v| ≤ p.w^n*p.err) :
    Pair p (n+1) u v := by
  have hh : p.w^n + p.w^n ≤ p.w^(n+1) := Quant.add p.w2 (by simp)
  have he : |v| ≤ p.w^n+p.w^n := by
    refine le_trans (show |v| ≤ |u|+|u-v| by
      simpa only [sub_sub_cancel] using abs_sub u (u-v)) (add_le_add hu ?_)
    exact hd.trans (mul_le_of_le_one_right (pow_nonneg p.w0.le n) p.es)
  have hw := power p.w1 (Nat.le_succ n)
  exact ⟨hu.trans hw,he.trans hh,hd.trans (mul_le_mul_of_nonneg_right hw p.ep.le)⟩

end Pair

namespace Duo

theorem rot_pair (h : Duo p n P Q) : Duo p (n+2) (rot P) (rot Q) := by
  have a : Pair p n P.m Q.m := h .frame1
  have b : Pair p n P.u Q.u := h .frame3
  intro i
  cases i
  · exact (a.neg.sub b.two).monotone (by omega)
  · exact (a.two.add b).monotone (by omega)
  · simp only [coord,rot,neg_mul]
    exact a.two.neg.monotone (by omega)

theorem gram_pair (h : Duo p n Y Z') (g : Duo p m P Q) :
    Pair p (n+m+12) (gram Y P) (gram Z' Q) := by
  have formula (A B : W) : gram A B =
      (A.m*B.u + A.u*B.m + 2*A.u*B.u + (A.m+2*A.u)*B.v + A.v*(B.m+2*B.u))/6 +
       A.v*B.v/4 := by simp only [gram,height,X,Z]; ring
  have a : Pair p n Y.m Z'.m := h .frame1
  have b : Pair p n Y.u Z'.u := h .frame3
  have c : Pair p n Y.v Z'.v := h .curvature
  have d : Pair p m P.m Q.m := g .frame1
  have e : Pair p m P.u Q.u := g .frame3
  have f : Pair p m P.v Q.v := g .curvature
  rw [formula,formula]
  exact (((((((a.mul e).add (b.mul d)).add (b.two.mul e)).add
    ((a.add b.two).mul f)).add (c.mul (d.add e.two))).div
    (by norm_num : (1:ℝ) ≤ 6)).add ((c.mul f).div (by norm_num : (1:ℝ) ≤ 4))).monotone
      (by omega)

end Duo
end Bianchi32.Quant

