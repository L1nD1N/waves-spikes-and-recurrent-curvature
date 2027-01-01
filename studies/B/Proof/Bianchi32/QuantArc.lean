module
public import Bianchi32.Segments

@[expose] public section
noncomputable section
namespace Bianchi32.Quant
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport

/-! Arcs from direct terminal derivative bounds. The analytic estimates
give a direct bound on the last section. We encode this bound in the
original Arc interface using an auxiliary comparison sequence. Only its
terminal speed is identified with a measured angular derivative. -/

/-- Comparison sequence with initial speed u, doubled at each scale. The error
coefficient is 2/1000 since b 1 = (3/2)/1000 * a 0 has to be paid by e 0. -/
def envelope (K : ℕ) (u : ℝ) (hu : 0 < u) : Blocks K where
  a i := u*2^i
  b i := if i = 0 then 0 else 1/1000*(3/4)^i*(u*2^i)
  J i := 2^i
  D _ := 2
  e i := 2/1000*(3/4)^i
  spent i := 8/1000*(1-(3/4)^i)
  apos := by simpa using hu
  bzero := ite_eq_left rfl
  spzero := by simp
  Jpos i _ := by
    positivity
  bnonneg i _ := by
    split
    · exact le_rfl
    · positivity
  epos i _ := by
    positivity
  expand _ _ := by
    norm_num
  budget i _ := by
    have h : (0:ℝ) ≤ (3/4)^i := by positivity
    have h' : (3/4:ℝ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    constructor <;> linarith only [h,h']
  step i _ := by
    rw [pow_succ]
    ring
  small i _ := by
    have h : (0:ℝ) ≤ (3/4)^i := by positivity
    linarith only [h]
  upper i _ := by
    have h : (0:ℝ) ≤ (3/4)^i*2^i := by positivity
    rw [pow_succ]
    linarith only [h]
  lowerA i _ _ := by
    have h : 0 ≤ (3/4)^i*(u*2^i) := by positivity
    rw [pow_succ]
    linarith only [h]
  upperB i _ _ := by
    have h : 0 ≤ (3/4)^i*(u*2^i) := by positivity
    rw [ite_eq_right i.succ_ne_zero,pow_succ,pow_succ]
    split <;> linarith only [h]

/-- The envelope normalized to a prescribed terminal speed v. -/
theorem exists_envelope {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : 0 < v) :
    ∃ H : Blocks K, (∀ i, H.J i = 2^i) ∧ H.a K = v ∧
      H.b K = 1/1000*(3/4)^K*v := by
  have he : v/2^K*2^K = v := div_mul_cancel₀ v (by positivity)
  refine ⟨envelope K (v/2^K) (by positivity),fun _ => rfl,he,?_⟩
  change (if K = 0 then (0:ℝ) else 1/1000*(3/4)^K*(v/2^K*2^K)) =
    1/1000*(3/4)^K*v
  rw [ite_eq_right hK.ne',he]

/-- Direct terminal bounds on [-r,r] give an arc. Both barriers are measured in
the final angle itself, with displacement from the mean value theorem. -/
theorem arc_of_direct {O : Set Data} {K : ℕ} {c : Center} {T r R C : ℝ}
    {p q l : ℝ → ℝ} {f : ℝ → Data} (hK : 0 < K) (hT : (K:ℝ) < T) (hr : 0 < r)
    (hR : 0 < R) (hC : 1 ≤ C) (h0 : p 0 = c 0 ∧ q 0 = c 1 ∧ l 0 = c 2)
    (hf : ContinuousOn f (Icc (-r) r))
    (hs : ∀ x ∈ Icc (-r) r, LateState O K (f x) ∧
      RayAt (f x) T (p x) (q x) (l x) (c 3))
    (hd : ∀ x ∈ Icc (-r) r, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧
      DifferentiableAt ℝ l x ∧ 2*R ≤ r * deriv p x ∧
      |deriv q x| ≤ C * (3/4)^K * deriv p x ∧
      |deriv l x| ≤ C * (3/4)^K * deriv p x) :
    Nonempty (Arc O K c (1000*C) R) := by
  have hv : ∀ x ∈ Icc (-r) r, 0 < deriv p x := fun x hx => lt_of_not_ge fun h => by
    linarith only [(hd x hx).2.2.2.1,hR,mul_nonneg hr.le (sub_nonneg.mpr h)]
  have hb : ∀ a b : ℝ, -r ≤ a → b ≤ r → b-a = r → Barrier K p a b R := by
    intro a b ha hb hab
    have hi : Icc a b ⊆ Icc (-r) r := Icc_subset_Icc ha hb
    have hc : ContinuousOn p (Icc a b) := fun x hx =>
      (hd x (hi hx)).1.continuousAt.continuousWithinAt
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope p (deriv p)
      (by linarith only [hab,hr] : a < b) hc
      (fun t ht => (hd t (hi (Ioo_subset_Icc_self ht))).1.hasDerivAt)
    rw [hab,eq_div_iff hr.ne'] at he
    refine ⟨K,1,p,le_rfl,zero_lt_one,hc,?_,fun t ht => ?_⟩
    · linarith only [he,(hd x (hi (Ioo_subset_Icc_self hx))).2.2.2.1,
        le_abs_self (p b-p a)]
    · have ht' := hi (Ioo_subset_Icc_self ht)
      obtain ⟨H,_,hH,_⟩ := exists_envelope hK (hv t ht')
      have hk : H.a K = |deriv p t| := hH.trans (abs_of_pos (hv t ht')).symm
      exact ⟨(hd t ht').1,1,H,zero_le_one,by linarith only [hk],hk,le_rfl⟩
  have htan : ∀ x ∈ Ioo (-r) r, DifferentiableAt ℝ p x ∧ DifferentiableAt ℝ q x ∧
      DifferentiableAt ℝ l x ∧
      ∃ H : Blocks K, (∀ i ≤ K, H.J i ≤ 1000*C * 2^i) ∧ 2^K ≤ 1000*C * H.J K ∧
        H.a K = deriv p x ∧ |deriv q x| ≤ 1000*C * H.b K ∧
        |deriv l x| ≤ 1000*C * H.b K := by
    intro x hx
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨hp,hq,hl,_,hq',hl'⟩ := hd x hx'
    obtain ⟨H,hJ,ha,hbK⟩ := exists_envelope hK (hv x hx')
    have hk : 1000*C * H.b K = C * (3/4)^K * deriv p x := by
      rw [hbK]
      ring
    have h2 : ∀ i : ℕ, (2:ℝ)^i ≤ 1000*C * 2^i := by
      intro i
      have h : (0:ℝ) ≤ 2^i := by positivity
      linarith only [h,mul_nonneg (sub_nonneg.mpr hC) h]
    refine ⟨hp,hq,hl,H,fun i _ => ?_,?_,ha,hq'.trans hk.ge,hl'.trans hk.ge⟩
    · rw [hJ]
      exact h2 i
    · rw [hJ]
      exact h2 K
  exact ⟨{
    l := -r
    r := r
    z := 0
    T := T
    p := p
    q := q
    lam := l
    data := fun x => f x
    lz := by linarith only [hr]
    zr := hr
    scale := hT
    center := h0
    cp := fun x hx => (hd x hx).1.continuousAt.continuousWithinAt
    cq := fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt
    cl := fun x hx => (hd x hx).2.2.1.continuousAt.continuousWithinAt
    cd := hf.domRestrict
    realization := fun x => hs x x.property
    tangent := htan
    left := hb (-r) 0 le_rfl hr.le (by ring)
    right := hb 0 r (by linarith only [hr]) le_rfl (by ring) }⟩

end Bianchi32.Quant
