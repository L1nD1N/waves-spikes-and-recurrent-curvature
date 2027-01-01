module
public import Bianchi32.QuantPlan

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


/-! The taper and the choice of a full dyadic series. The very high
powers below are only used for separation of scales. -/

variable {O : Set Data}

structure Ladder (W : Occ.Window O) where
  X : ℝ
  Y : ℝ
  c : ℝ
  base : 10^60 ≤ X
  larger : X ≤ Y
  floor : 72*W.C ≤ Y
  factor : 1 < c
  power : c^10000 = 2
  decay : ∀ w : ℝ, Y ≤ w → (w^10000)^30 * Real.exp (-w) ≤ 1

namespace Ladder
variable {W : Occ.Window O} (l : Ladder W)

def x (K i : ℕ) := l.X*l.c^min i (K-i)
def w (i : ℕ) := l.Y*l.c^i
def t (i : ℕ) := l.w i ^ 10000

theorem xp : 0 < l.X := by linarith only [l.base]
theorem yp : 0 < l.Y := l.xp.trans_le l.larger
theorem cp : 0 < l.c := zero_lt_one.trans l.factor

theorem grow (i : ℕ) : l.Y ≤ l.w i :=
  le_mul_of_one_le_right l.yp.le (one_le_pow₀ l.factor.le)

def atIndex (K i : ℕ) : Plan where
  x := l.x K i
  w := l.w i
  T := l.t i
  large := l.base.trans (le_mul_of_one_le_right l.xp.le (one_le_pow₀ l.factor.le))
  le := mul_le_mul l.larger (Quant.power l.factor.le (min_le_left _ _))
    (pow_nonneg l.cp.le _) l.yp.le
  long := le_rfl
  exp := l.decay _ (l.grow _)

theorem twice (i : ℕ) : l.t (i+1) = 2*l.t i := by
  rw [t,t,w,w,pow_succ l.c i,←mul_assoc l.Y,mul_pow,l.power,mul_comm]

theorem scale (i : ℕ) : l.t i = l.t 0*2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [twice,ih,pow_succ]; ring

theorem taper (K i : ℕ) : Occ.taperAt (1/l.X) (1/l.c) K i = 1/(l.atIndex K i).x := by
  change 1/l.X * (1/l.c)^min i (K-i) = 1/(l.X*l.c^min i (K-i))
  rw [one_div_pow,div_mul_div_comm,one_mul]

theorem schedule (K : ℕ) :
    Occ.Schedule W l.t (Occ.taperAt (1/l.X) (1/l.c) K) (fun i => (l.atIndex K i).scale) := by
  refine ⟨?_,l.twice,?_,?_,fun i => le_rfl⟩
  · intro i
    rw [l.taper]
    exact (l.atIndex K i).level W (l.floor.trans (l.grow i))
  · intro i; rw [l.taper]; exact le_rfl
  · intro i; rw [l.taper]; exact le_rfl

theorem right (K i : ℕ) (h : i ≤ K) :
    (l.atIndex K i).x^10000 * l.t i ≤ l.X^10000 * l.t K := by
  change (l.X*l.c^min i (K-i))^10000 * l.t i ≤ _
  rw [mul_pow,pow_right_comm,l.power,l.scale i,l.scale K]
  have h0 := (l.atIndex K 0).T0
  change 0 < l.t 0 at h0
  rw [show l.X^10000 * 2^min i (K-i) * (l.t 0*2^i) =
    l.X^10000 * (l.t 0 * 2^(min i (K-i)+i)) by rw [pow_add]; ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Quant.power (by norm_num) (by omega)) h0.le) (pow_nonneg l.xp.le _)

theorem start (K : ℕ) : (l.atIndex K 0).x = l.X := by simp [atIndex,x]
theorem stop (K : ℕ) : (l.atIndex K K).x = l.X := by simp [atIndex,x]

end Ladder

theorem exists_ladder (W : Occ.Window O) {E : Set ℝ} (he : E.Countable) :
    ∃ (l : Ladder W) (C : Set Center), IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
    ∀ K : ℕ, ∃ c ∈ C, Nonempty (Occ.Track W l.t (fun i => 1/(l.atIndex K i).x)
      (fun i => (l.atIndex K i).scale) K c) := by
  let c : ℝ := (2:ℝ)^((10000:ℕ):ℝ)⁻¹
  have hc : c^10000 = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by decide)
  have hc₀ : 0 < c := by unfold c; positivity
  have hc₁ : 1 < c := by
    by_contra! h
    linarith only [hc,pow_le_one₀ hc₀.le h (n := 10000)]
  have hc₂ : c ≤ 2 := (single hc₁.le (by decide : 1 ≤ 10000)).trans_eq hc
  obtain ⟨a₀,h₀,H⟩ := Occ.select W he (r := 1/c)
    (one_div_le_one_div_of_le hc₀ hc₂) ((div_lt_iff₀ hc₀).mpr (by linarith))
  let X := max (10^60:ℝ) (1/a₀+1)
  have hx : 10^60 ≤ X := le_max_left _ _
  have hx' : 0 < X := by linarith
  obtain ⟨C,hC,hg,h⟩ := H (1/X) (by positivity)
    ((one_div_lt hx' h₀).mpr ((lt_add_one _).trans_le (le_max_right _ _)))
  obtain ⟨b,hb⟩ := eventually_atTop.mp
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (10000*30)).eventually
      (gt_mem_nhds zero_lt_one))
  let Y := max (max X (72*W.C)) b
  let l : Ladder W :=
    ⟨X,Y,c,hx,(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _),hc₁,hc,fun w hw => by
        rw [←pow_mul]
        exact (hb w ((le_max_right _ _).trans hw)).le⟩
  refine ⟨l,C,hC,hg,?_⟩
  intro K
  rw [show (fun i => 1/(l.atIndex K i).x) = Occ.taperAt (1/l.X) (1/l.c) K
    from funext (fun i => (l.taper K i).symm)]
  exact h.choose _ _ K (l.schedule K)

end Bianchi32.Quant

