module
public import Transition.TiltChart
public import Transition.BackgroundTaub
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace Transition.InteriorSeed
open Filter Set Tilt
open scoped Topology

/-! # The prescribed curvature center and the initial errors

The limiting point is a pure curvature wall with the positive sign of n.
We measure the four initial errors in the central normalization c = 1.
-/

def dRef (m : ℝ) := 12/(4+m^2)
def nRef (m : ℝ) := m*dRef m/(2*VI.rho)
def target (m : ℝ) : VI := ⟨-1,dRef m,0,0,nRef m,0⟩

theorem dRef_pos (m : ℝ) : 0 < dRef m := by unfold dRef; positivity

theorem dRef_three_halves : dRef (3/2) = 48/25 := by norm_num [dRef]

theorem nRef_pos {m : ℝ} (hm : 0 < m) : 0 < nRef m := by
  have hd := dRef_pos m
  unfold nRef VI.rho
  positivity

theorem nRef_sq (m : ℝ) : nRef m ^ 2 = dRef m*(3-dRef m)/3 := by
  rw [nRef, div_pow, mul_pow, mul_pow, VI.rho_sq]
  unfold dRef
  field_simp
  ring

theorem target_delta (m : ℝ) : 0 < (target m).delta := by
  simp only [VI.delta, target, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero]
  exact sq_pos_of_pos (dRef_pos m)

theorem target_shear (m : ℝ) : (target m).U = Background.taub m 0 := by
  have hd := dRef_pos m
  have hr : 0 < VI.rho := by unfold VI.rho; positivity
  funext i
  fin_cases i <;> simp [target, VI.U, VI.delta, VI.num, Background.taub,
    Wall.taubT, Wall.taubS, nRef]
  field_simp

def budget (m : ℝ) (q : VI) := |q.d - dRef m| + q.a + q.r^2

structure Close (m ε : ℝ) (q : VI) : Prop where
  shear : ‖(q.base 1).U - Background.taub m 0‖ ≤ ε
  tilt : |(q.base 1).e| ≤ ε
  twist : |(q.base 1).N| ≤ ε
  speed : |(q.base 1).c - 1| ≤ ε

structure Candidate (m ε : ℝ) (q : VI) : Prop extends Close m ε q where
  gauss : q.G = 0
  momentum : q.momentum = 0
  center : q.x = -1
  d_eq : q.d = dRef m
  rpos : 0 < q.r
  apos : 0 < q.a
  n_lower : nRef m/2 ≤ q.n
  npos : 0 < q.n
  budget : budget m q ≤ ε

variable {m ε : ℝ} {q : VI}

theorem Candidate.d_three_halves (h : Candidate (3/2) ε q) :
    q.d = 48/25 := h.d_eq.trans dRef_three_halves

theorem Candidate.timelike (h : Candidate m ε q) : 0 < q.d ∧ 0 < q.delta :=
  q.timelike h.gauss h.momentum h.rpos.ne'

theorem Candidate.nonzero_twist (h : Candidate m ε q) : q.twist 1 1 1 ≠ 0 :=
  q.twist_ne one_ne_zero one_ne_zero one_ne_zero h.rpos.ne'

theorem Candidate.strength_pos (h : Candidate m ε q) : 0 < (q.base 1).N :=
  div_pos (mul_pos (by norm_num) (sq_pos_of_pos h.rpos)) h.timelike.2

section Limits
variable {α : Type*} {l : Filter α} {Q : α → VI}

/-- Componentwise convergence implies all the central estimates. The
square of r suffices since the differentiated shear depends only on
x,d,b,n,a and the twist strength is quadratic in r. -/
theorem close_of_tendsto
    (hx : Tendsto (fun i => (Q i).x) l (𝓝 (-1)))
    (hd : Tendsto (fun i => (Q i).d) l (𝓝 (dRef m)))
    (hb : Tendsto (fun i => (Q i).b) l (𝓝 0))
    (hn : Tendsto (fun i => (Q i).n) l (𝓝 (nRef m)))
    (ha : Tendsto (fun i => (Q i).a) l (𝓝 0))
    (hr : Tendsto (fun i => (Q i).r^2) l (𝓝 0)) (hε : 0 < ε) :
    ∀ᶠ i in l, Close m ε (Q i) := by
  have hΔ : Tendsto (fun i => (Q i).delta) l (𝓝 (target m).delta) :=
    (hd.pow 2).sub (ha.pow 2)
  have hnum (j : Fin 4) : Tendsto (fun i => (Q i).num j) l (𝓝 ((target m).num j)) := by
    fin_cases j
    · exact (hd.neg.mul (tendsto_const_nhds.add hx)).add (tendsto_const_nhds.mul (ha.pow 2))
    · exact tendsto_const_nhds.mul ((hd.mul hb).sub (ha.mul hn))
    · exact ha.mul ((tendsto_const_nhds.add hx).sub (tendsto_const_nhds.mul hd))
    · exact tendsto_const_nhds.mul ((hd.mul hn).sub (ha.mul hb))
  have hU : Tendsto (fun i => (Q i).U) l (𝓝 (Background.taub m 0)) := by
    rw [← target_shear]
    refine tendsto_pi_nhds.mpr fun j => ?_
    exact (tendsto_const_nhds.mul (hnum j)).div hΔ (target_delta m).ne'
  have he : Tendsto (fun i => (Q i).a/(Q i).d) l (𝓝 0) := by
    simpa [Pi.div_def] using ha.div hd (dRef_pos m).ne'
  have hN : Tendsto (fun i => (Q i).N) l (𝓝 0) := by
    simpa [VI.N, Pi.div_def] using (hr.const_mul 12).div hΔ (target_delta m).ne'
  filter_upwards [Metric.tendsto_nhds.mp hU ε hε, Metric.tendsto_nhds.mp he ε hε,
    Metric.tendsto_nhds.mp hN ε hε] with i hu he' hn'
  refine ⟨?_,?_,?_,?_⟩
  · rw [dist_eq_norm] at hu
    exact hu.le
  · rw [VI.base_e _ one_ne_zero]
    simpa only [Real.dist_eq,sub_zero] using he'.le
  · simpa [VI.base,Real.dist_eq] using hn'.le
  · simpa [VI.base] using hε.le

end Limits
end Transition.InteriorSeed
