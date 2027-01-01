module
public import Transition.JointBase

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Wall Filter
open scoped Matrix Real Topology

/-! Positive finite limits of the cut argument. The scalar equations
give local continuity of every value and rate via t = −log z. The
incoming matching is evaluated in regular coordinates before taking
the limit. In particular the truncated phase is continuous at z = 1. -/

variable {m x : ℝ} {b : ℝ → Frame} {κ L z : ℕ → ℝ} {l : Filter ℕ}

private structure JetLim (l : Filter ℕ) (f : ℕ → Jet) (j : Jet) : Prop where
  val : Tendsto (fun i => (f i).val) l (𝓝 j.val)
  rate : Tendsto (fun i => (f i).rate) l (𝓝 j.rate)

private structure PairLim (l : Filter ℕ) (p : ℕ → Pair) (q : Pair) : Prop where
  J : JetLim l (fun i => (p i).J) q.J
  Y : JetLim l (fun i => (p i).Y) q.Y

private lemma jet_limit {f : ℝ → Jet} {a : ℝ}
    (hf : JetAt a (fun t => f (waveNumber 1 t)) (-Real.log x))
    (hp : 0 < x) (hz : Tendsto z l (𝓝 x)) :
    JetLim l (fun i => f (z i)) (f x) := by
  have ht := (hz.log hp.ne').neg
  have hpos := hz.eventually (lt_mem_nhds hp)
  constructor
  · have h := hf.1.continuousAt.tendsto.comp ht
    simp only [waveNumber,neg_neg,Real.exp_log hp,one_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with i hi
    simp only [Function.comp_apply,neg_neg,Real.exp_log hi]
  · have h := hf.2.continuousAt.tendsto.comp ht
    simp only [waveNumber,neg_neg,Real.exp_log hp,one_mul] at h
    refine h.congr' ?_
    filter_upwards [hpos] with i hi
    simp only [Function.comp_apply,neg_neg,Real.exp_log hi]

private lemma pair_limits (h : Basis m b) (hp : 0 < x) (hz : Tendsto z l (𝓝 x)) :
    PairLim l (fun i => (b (z i)).zero) (b x).zero ∧
    PairLim l (fun i => (b (z i)).trans) (b x).trans := by
  have hd := h.ode 1 one_pos (-Real.log x)
  exact ⟨⟨jet_limit (f := fun z => (b z).zero.J) hd.zeroJ hp hz,
          jet_limit (f := fun z => (b z).zero.Y) hd.zeroY hp hz⟩,
         ⟨jet_limit (f := fun z => (b z).trans.J) hd.transJ hp hz,
          jet_limit (f := fun z => (b z).trans.Y) hd.transY hp hz⟩⟩

section Algebra
variable {h : ℕ → ℝ} {p q : ℕ → Pair} {a c : Pair}
  {f g v : ℕ → Jet} {j k w : Jet}

private lemma PairLim.eval (hp : PairLim l p a) (u v : ℝ) :
    JetLim l (fun i => (p i).eval u v) (a.eval u v) :=
  ⟨(hp.J.val.const_mul u).add (hp.Y.val.const_mul v),
   (hp.J.rate.const_mul u).add (hp.Y.rate.const_mul v)⟩

private lemma d_limit (hh : Tendsto h l (𝓝 0)) :
    Tendsto (fun i => d (h i)) l (𝓝 (d 0)) :=
  ((hh.pow 2).const_add 1).inv₀ (by norm_num)

private lemma crossU_finite (out : Bool) (m : ℝ) (hh : Tendsto h l (𝓝 0))
    (hf : JetLim l f j) (hg : JetLim l g k) (hv : JetLim l v w) :
    Tendsto (fun i => crossU out m (h i) (f i) (g i) (v i)) l (𝓝 (crossU out m 0 j k w)) :=
  (hv.val.mul (hg.rate.add ((((hh.pow 2).const_mul (2*m)).mul (d_limit hh)).mul
    (hf.val.add (hg.val.const_mul (sign out)))))).sub (hv.rate.mul hg.val)

private lemma crossV_finite (m : ℝ) (hf : JetLim l f j) (hg : JetLim l g k)
    (hv : JetLim l v w) :
    Tendsto (fun i => crossV m (f i) (g i) (v i)) l (𝓝 (crossV m j k w)) :=
  (hv.val.mul (hf.rate.add (hg.val.const_mul m))).sub (hv.rate.mul hf.val)

private lemma edge_finite (out : Bool) (m : ℝ) (hh : Tendsto h l (𝓝 0))
    (hp : PairLim l p a) (hq : PairLim l q c) :
    Tendsto (fun i => columns (edge out m (h i) (p i) (q i))) l
      (𝓝 (columns (edge out m 0 a c))) := by
  have ht := ((hh.pow 2).const_sub 1).mul (d_limit hh)
  have hd := (d_limit hh).const_mul (sign out * π)
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro b
  let r := basis b
  have hu := hp.eval (r 0) (r 1)
  have hw := hq.eval (r 2) (r 3)
  fin_cases i
  · exact (ht.mul_const (r 0)).add (hd.mul (crossU_finite out m hh hu hw hp.Y))
  · exact (ht.mul_const (r 1)).sub (hd.mul (crossU_finite out m hh hu hw hp.J))
  · exact (ht.mul_const (r 2)).sub (hd.mul (crossV_finite m hu hw hq.Y))
  · exact (ht.mul_const (r 3)).add (hd.mul (crossV_finite m hu hw hq.J))

end Algebra

private lemma edge_at_zero (out : Bool) (m : ℝ) (p q : Pair) :
    columns (edge out m 0 p (window out m 0 q)) = 1 := by
  rw [← columns_id]
  apply congrArg columns
  funext r i
  fin_cases i <;> simp [edge,window,oriented,crossU,crossV,offset,Pair.eval,th,d]

/-- At either end with finite positive limiting argument, the unscaled
matching tends to the identity. -/
theorem plain_finite (h : Basis m b) (hL : Tendsto L l atTop)
    (hp : 0 < x) (hz : Tendsto z l (𝓝 x)) (out : Bool) :
    Tendsto (fun i => E out m 0 (decay m (L i)) (b (z i))) l (𝓝 1) := by
  obtain ⟨hu,hv⟩ := pair_limits h hp hz
  have hh : Tendsto (fun i => decay m (L i)) l (𝓝 0) := (decay_zero h.pos).comp hL
  have hw : PairLim l (fun i => window out m (decay m (L i)) (b (z i)).trans)
      (window out m 0 (b x).trans) :=
    ⟨⟨hh.mul hv.J.val,hh.mul (hv.J.rate.sub (hv.J.val.const_mul (sign out * m)))⟩,
     ⟨hh.mul hv.Y.val,hh.mul (hv.Y.rate.sub (hv.Y.val.const_mul (sign out * m)))⟩⟩
  have he := edge_finite out m hh hu hw
  rw [edge_at_zero] at he
  refine he.congr' ?_
  filter_upwards [hz.eventually (lt_mem_nhds hp)] with i hi
  exact (congrArg columns (funext (endpoint_edge out m _ (h.scalar.valid _ hi)))).symm

private lemma shifted_limit (h : Basis m b) (hp : 0 < x) (hz : Tendsto z l (𝓝 x)) :
    PairLim l (fun i => shift (phaseAt (z i)) (b (z i)).zero)
      (shift (phaseAt x) (b x).zero) := by
  have hu := (pair_limits h hp hz).1
  have hc : Tendsto (fun i => phaseAt (z i)) l (𝓝 (phaseAt x)) :=
    (((tendsto_const_nhds.min hz).log (lt_min zero_lt_one hp).ne').const_mul wr).const_sub 0
  exact ⟨hu.J,hu.Y.val.sub (hc.mul hu.J.val),hu.Y.rate.sub (hc.mul hu.J.rate)⟩

private lemma incoming_limit {r : ℕ → ℝ} (h : Basis m b) (hp : 0 < x)
    (hz : Tendsto z l (𝓝 x)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => columns (edge false m (r i) (shift (phaseAt (z i)) (b (z i)).zero)
      (inPair m (r i) (jAt m b (z i)) (yAt m b (z i))))) l (𝓝 (jumpAt m b x)) := by
  have hv := (pair_limits h hp hz).2
  have hq : Tendsto (fun i => z i ^ m) l (𝓝 (x ^ m)) := hz.rpow_const (Or.inl hp.ne')
  have hn := (Real.rpow_pos_of_pos hp m).ne'
  have hj : JetLim l (fun i => jAt m b (z i)) (jAt m b x) :=
    ⟨hv.J.val.div hq hn,(hv.J.rate.add (hv.J.val.const_mul m)).div hq hn⟩
  have hy : JetLim l (fun i => yAt m b (z i)) (yAt m b x) :=
    ⟨hq.mul hv.Y.val,hq.mul (hv.Y.rate.sub (hv.Y.val.const_mul m))⟩
  have hw : PairLim l (fun i => inPair m (r i) (jAt m b (z i)) (yAt m b (z i)))
      (inPair m 0 (jAt m b x) (yAt m b x)) :=
    ⟨hj,(hr.pow 2).mul hy.val,(hr.pow 2).mul (hy.rate.add (hy.val.const_mul (2*m)))⟩
  rw [jumpAt,← eq9 m _ _ (yAt m b x)]
  exact edge_finite false m hr (shifted_limit h hp hz) hw

/-- At fixed positive limiting horizon scale, conjugation must precede
the limit. The regular incoming column survives the vanishing cut. -/
theorem minus_finite (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hp : 0 < x)
    (hx : Tendsto (fun i => zin (κ i) (L i)) l (𝓝 x)) :
    Tendsto (fun i => minus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l
      (𝓝 (jumpAt m b x)) := by
  have hh : Tendsto (fun i => decay m (L i)) l (𝓝 0) := (decay_zero h.pos).comp hL
  refine (incoming_limit h hp hx hh).congr' ?_
  filter_upwards [hk] with i hi
  have hz := zin_pos hi (L i)
  exact (congrArg columns (funext (conjugate_in m (decay m (L i)) (phaseAt (zin (κ i) (L i)))
    (h.scalar.valid _ hz) (Real.rpow_pos_of_pos hi m).ne' (Real.rpow_pos_of_pos hz m).ne'
    (zin_pow hi m (L i))))).symm

/-- Continuity of the limiting jump along every positive finite
argument, including the point where the logarithmic shift is clipped. -/
theorem jump_finite (h : Basis m b) (hp : 0 < x) (hz : Tendsto z l (𝓝 x)) :
    Tendsto (fun i => jumpAt m b (z i)) l (𝓝 (jumpAt m b x)) := by
  simpa only [eq9,jumpAt] using incoming_limit h hp hz (r := fun _ => 0) tendsto_const_nhds

end Transition.Joint
