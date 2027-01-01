module
public import Transition.CrossoverLimit

@[expose] public section
noncomputable section
namespace Transition.Crossover
open Shear Filter
open scoped Matrix Real Topology

/-! Sufficient scalar hypotheses at z → 0⁺. The additive phase k is
arbitrary. The same coefficient shift, evaluated at the incoming x,
is used at both cuts. -/

def phase (k z : ℝ) := k - wr*Real.log z
def localPair (k : ℝ) (b : ℝ → Frame) (z : ℝ) := shift (phase k z) (b z).zero
def jAt (m : ℝ) (b : ℝ → Frame) (z : ℝ) := regular m (z^m) (b z).trans
def yAt (m : ℝ) (b : ℝ → Frame) (z : ℝ) := singular m (z^m) (b z).trans

structure Near (m C k B : ℝ) (b : ℝ → Frame) : Prop where
  valid : ∀ z, 0 < z → (b z).valid
  J : Tendsto (fun z => (b z).zero.J.val) (𝓝[>] 0) (𝓝 1)
  Jd : Tendsto (fun z => (b z).zero.J.rate) (𝓝[>] 0) (𝓝 0)
  Jlog : Tendsto (fun z => Real.log z * (b z).zero.J.rate) (𝓝[>] 0) (𝓝 0)
  H : Tendsto (fun z => (localPair k b z).Y.val) (𝓝[>] 0) (𝓝 B)
  Hd : Tendsto (fun z => (localPair k b z).Y.rate) (𝓝[>] 0) (𝓝 wr)
  j : Tendsto (fun z => (jAt m b z).val) (𝓝[>] 0) (𝓝 (star m C))
  jd : Tendsto (fun z => (jAt m b z).rate) (𝓝[>] 0) (𝓝 0)
  y : Tendsto (fun z => (yAt m b z).val) (𝓝[>] 0) (𝓝 (-C))
  yd : Tendsto (fun z => (yAt m b z).rate) (𝓝[>] 0) (𝓝 0)
  ylog : Tendsto (fun z => Real.log z * (yAt m b z).rate) (𝓝[>] 0) (𝓝 0)

variable {α : Type*} {l : Filter α} {x z h D : α → ℝ}
  {m C k B : ℝ} {b : ℝ → Frame}

lemma zero_mul_limit {f g : α → ℝ} {a : ℝ} (hf : Tendsto f l (𝓝 0))
    (hg : Tendsto g l (𝓝 a)) : Tendsto (fun t => f t*g t) l (𝓝 0) := by
  simpa only [zero_mul] using hf.mul hg

lemma mul_zero_limit {f g : α → ℝ} {a : ℝ} (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 0)) : Tendsto (fun t => f t*g t) l (𝓝 0) := by
  simpa only [mul_zero] using hf.mul hg

lemma square_zero (hh : Tendsto h l (𝓝 0)) :
    Tendsto (fun t => h t^2) l (𝓝 0) := by simpa using hh.pow 2

theorem Near.incoming (hb : Near m C k B b)
    (hx : Tendsto x l (𝓝[>] 0)) (hh : Tendsto h l (𝓝 0)) :
    EndData l h (fun t => localPair k b (x t))
      (fun t => inPair m (h t) (jAt m b (x t)) (yAt m b (x t))) (star m C) 0 := by
  have hj := hb.J.comp hx
  have hy := hb.H.comp hx
  have hd := hb.jd.comp hx
  have he := zero_mul_limit (square_zero hh)
    ((hb.yd.comp hx).add ((hb.y.comp hx).const_mul (2*m)))
  exact ⟨hh,⟨hb.Jd.comp hx,zero_mul_limit hh hj⟩,
    ⟨hb.Hd.comp hx,zero_mul_limit hh hy⟩,
    ⟨hb.j.comp hx,mul_zero_limit hj hd,mul_zero_limit hy hd⟩,
    ⟨zero_mul_limit (square_zero hh) (hb.y.comp hx),mul_zero_limit hj he,mul_zero_limit hy he⟩⟩

lemma product_log {f : ℝ → ℝ} (hf : Tendsto (fun z => Real.log z*f z) (𝓝[>] 0) (𝓝 0))
    (hz : Tendsto z l (𝓝[>] 0)) (hd : ∀ᶠ t in l, 0 ≤ D t ∧ D t ≤ -Real.log (z t)) :
    Tendsto (fun t => D t*f (z t)) l (𝓝 0) := by
  have hh := (hf.comp hz).norm
  rw [norm_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hd] with t ht
  simp only [Function.comp_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (ht.2.trans (neg_le_abs _)) (abs_nonneg _)

lemma phase_difference {x z D : ℝ} (he : D = Real.log x - Real.log z) (k : ℝ) :
    phase k z - phase k x = wr*D := by
  unfold phase
  rw [he]
  ring

lemma shift_difference_val {x z D : ℝ} (he : D = Real.log x - Real.log z)
    (k : ℝ) (b : ℝ → Frame) :
    (shift (phase k x) (b z).zero).Y.val =
      (localPair k b z).Y.val + wr*D*(b z).zero.J.val := by
  rw [←phase_difference he k]
  simp only [localPair,shift]
  ring

lemma shift_difference_rate {x z D : ℝ} (he : D = Real.log x - Real.log z)
    (k : ℝ) (b : ℝ → Frame) :
    (shift (phase k x) (b z).zero).Y.rate =
      (localPair k b z).Y.rate + wr*D*(b z).zero.J.rate := by
  rw [←phase_difference he k]
  simp only [localPair,shift]
  ring

lemma Near.shifted_zero {g : α → ℝ} (hb : Near m C k B b)
    (hz : Tendsto z l (𝓝[>] 0)) (he : ∀ᶠ t in l, D t = Real.log (x t)-Real.log (z t))
    (hg : Tendsto g l (𝓝 0)) (hdg : Tendsto (fun t => D t*g t) l (𝓝 0)) :
    Tendsto (fun t => (shift (phase k (x t)) (b (z t)).zero).Y.val*g t) l (𝓝 0) := by
  have hu := hdg.const_mul wr
  rw [mul_zero] at hu
  have ht := (mul_zero_limit (hb.H.comp hz) hg).add
    (zero_mul_limit hu (hb.J.comp hz))
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [he] with t ht
  simp only [Function.comp_apply,shift_difference_val ht]
  ring

theorem Near.outgoing (hb : Near m C k B b) (hz : Tendsto z l (𝓝[>] 0))
    (hh : Tendsto h l (𝓝 0)) (he : ∀ᶠ t in l, D t = Real.log (x t)-Real.log (z t))
    (hd : ∀ᶠ t in l, 0 ≤ D t ∧ D t ≤ -Real.log (z t))
    (hdh : Tendsto (fun t => D t*h t) l (𝓝 0)) :
    EndData l h (fun t => shift (phase k (x t)) (b (z t)).zero)
      (fun t => outPair m (h t) (jAt m b (z t)) (yAt m b (z t))) 0 (-C) := by
  have hj := hb.J.comp hz
  have hD := product_log hb.Jlog hz hd
  have hy : Tendsto (fun t => (shift (phase k (x t)) (b (z t)).zero).Y.rate) l (𝓝 wr) := by
    have hu := (hb.Hd.comp hz).add (hD.const_mul wr)
    rw [mul_zero,add_zero] at hu
    refine hu.congr' ?_
    filter_upwards [he] with t ht
    simp only [Function.comp_apply,shift_difference_rate ht]
    ring
  have hY := hb.shifted_zero hz he hh hdh
  have hjd := (hb.jd.comp hz).sub ((hb.j.comp hz).const_mul (2*m))
  have hdj := zero_mul_limit (square_zero hh) hjd
  have hdDj := (zero_mul_limit (zero_mul_limit hdh hh) hjd)
  have he' : Tendsto (fun t => D t*(h t^2*((jAt m b (z t)).rate-2*m*(jAt m b (z t)).val)))
      l (𝓝 0) := by
    refine hdDj.congr' (.of_forall fun _ => ?_)
    simp only [Function.comp_apply]
    ring
  refine ⟨hh,⟨hb.Jd.comp hz,zero_mul_limit hh hj⟩,
    ⟨hy,?_⟩,
    ⟨zero_mul_limit (square_zero hh) (hb.j.comp hz),mul_zero_limit hj hdj,
      hb.shifted_zero hz he hdj he'⟩,
    ⟨hb.y.comp hz,mul_zero_limit hj (hb.yd.comp hz),
      hb.shifted_zero hz he (hb.yd.comp hz) (product_log hb.ylog hz hd)⟩⟩
  simpa only [mul_comm] using hY

end Transition.Crossover
