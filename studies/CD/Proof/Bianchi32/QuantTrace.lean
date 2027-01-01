module
public import Bianchi32.QuantJoin
public import Bianchi32.CentralDiff

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Filter Set Flight Transport
open scoped Topology Real


variable {O : Set Data} {W : Occ.Window O} {l : Ladder W} {p : Plan}
  {K i : ℕ} {d : Data} {c : Center} {r t s ε x : ℝ} {D : ℝ → ℝ} {f : ℝ → Data}

structure Ribbon (h : Trace l K c) (D : ℝ → ℝ) (i : ℕ) (f : ℝ → Data) (r : ℝ) : Prop where
  center : f 0 = mark h i
  row : ∀ x ∈ Icc (-r) r, Node (l.atIndex K i) i (D x) (mark h i) f x
  origin : ∀ x ∈ Icc (-r) r, From O (h.time i) (f x)

theorem run_series (h : Trace l K c) (hr : 0 < r)
    (hw : l.X^10000 * (l.t K*r) ≤ 1) (hd : ∀ x ∈ Icc (-r) r, D x ≤ 1)
    (hf : Ribbon h D 0 f r) (hi : i ≤ K) :
    ∃ g : ℝ → Data, Ribbon h D i g r := by
  induction i with
  | zero => exact ⟨f,hf⟩
  | succ i ih =>
    obtain ⟨u,hu⟩ := ih (Nat.le_of_succ_le hi)
    have h₀ : i ≤ K := Nat.le_of_succ_le hi
    have ht : (l.atIndex K (i+1)).T = 2*(l.atIndex K i).T := l.twice i
    obtain ⟨g,hg,H⟩ := one_block (h.passes i hi) (at_mark h h₀) ht
      (l.layer_link K i) (l.funded K i) hr (l.fits h₀ hr.le hw) hd hu.center hu.row
    have he : advance (mark h i) (h.time (i+1)-h.time i) = mark h (i+1) := by
      rw [mark,mark,advance_add,add_sub_cancel]
    change g 0 = advance (mark h i) _ at hg
    rw [he] at hg
    refine ⟨g,hg,?_,?_⟩
    · intro x hx
      have hh := (H x hx).1
      rw [←he]
      exact hh
    · exact fun x hx => (hu.origin x hx).extend (H x hx).2

def baseRate (f : ℝ → Data) (x : ℝ) := |(jet f x).a| / (jet f x).j

theorem initial_rate (h : Site p d) (hc : Aligned d (f x) (p.layer/2))
    (ha : (jet f x).a = 1/√3) :
    0 < baseRate f x ∧ baseRate f x ≤ 1 ∧ 1 ≤ 2000*p.T*baseRate f x := by
  have hh := h.past hc
  have hj : 0 < (jet f x).j := zero_lt_one.trans_le hh
  have hu := support_upper (h.unit hc) (h.size hc)
  have he : 1 ≤ √3 ∧ √3 ≤ 2 := by
    constructor
    · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    · rw [Real.sqrt_le_iff]; norm_num
  have hb : 1/2 ≤ 1/√3 := one_div_le_one_div_of_le (by positivity) he.2
  rw [baseRate,ha,abs_of_pos (by positivity : 0 < 1/√3)]
  refine ⟨by positivity,(div_le_one hj).mpr (((div_le_one (by positivity)).mpr he.1).trans hh),?_⟩
  rw [←mul_div_assoc,le_div_iff₀ hj]
  linarith only [hu,mul_le_mul_of_nonneg_left hb p.T0.le]

theorem initial_control (h : Site p d) (hc : Aligned d (f x) (p.layer/2))
    (ha : (jet f x).a = 1/√3) (hb : (jet f x).b = 0) :
    Control (baseRate f x) (slack 0) (p.T*taper 0) (jet f x) := by
  have hj := zero_lt_one.trans_le (h.past hc)
  have hd := (initial_rate h hc ha).1
  have hh : baseRate f x * (jet f x).j = |(jet f x).a| := div_mul_cancel₀ _ hj.ne'
  have he : slack 0 = 0 := by norm_num [slack,taper]
  rw [he]
  refine ⟨hd,le_rfl,hj,by simpa only [sub_zero,one_mul] using hh.le,
    by simpa only [add_zero,one_mul] using hh.ge,?_,?_⟩
  · rw [hb,zero_mul]
  · rw [hb]; exact (mul_pos hd (mul_pos p.T0 (taper_pos 0))).le

end Bianchi32.Quant

