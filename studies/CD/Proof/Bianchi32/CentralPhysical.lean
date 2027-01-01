module
public import Bianchi32.CentralCurve

@[expose] public section
noncomputable section
namespace Bianchi32.Central.Final
open BianchiZero BianchiPast BianchiAttractor Set Filter Transport Co Quant
open scoped Real Topology

/-! Transfer the compact chart radius to the physical velocity.  The
correction carries a factor exp(-2L), where L can be taken to grow
linearly in the scale on each fixed compact family of good centers. -/

variable {C : Set Center} {c : Center} {E : Set ℝ} {a L r T : ℝ} {d e : Data}

theorem compact_margin (hc : IsCompact C) (hg : ∀ c ∈ C, Good E c) :
    ∃ a : ℝ, 0 < a ∧ ∀ c ∈ C, Free.Above (2*a) (loc c) := by
  let m := fun c => min (loc c).m (min (loc c).u (loc c).v)
  have hm : Continuous m := by
    have h (i : Fin 3) : Continuous (fun c => (atCenter c).1 i) :=
      (continuous_apply _).comp atCenter_cont.fst
    exact (h 0).min ((h 1).min (h 2))
  rcases C.eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨c,hc',hmin⟩ := hc.exists_isMinOn h hm.continuousOn
  obtain ⟨_,_,_,hm,hu,hv⟩ := hg c hc'
  have hp : 0 < m c := lt_min hm (lt_min hu hv)
  refine ⟨m c/2,by positivity,?_⟩
  intro b hb i
  have hh : m c ≤ m b := hmin hb
  rw [show 2*(m c/2) = m c by ring]
  exact hh.trans (by
    cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _))

theorem tiny_scale (ha : 0 < a) (ht : 0 < T) (hl : a*T ≤ L) :
    Free.tiny L * T ≤ 1/a := by
  rw [Free.tiny,neg_mul,Real.exp_neg,inv_mul_eq_div,div_le_div_iff₀ (Real.exp_pos _) ha]
  linarith only [Real.add_one_le_exp (2*L),hl,mul_pos ha ht]

structure Physical (T r : ℝ) (d e : Data) : Prop where
  pos : ∀ i, |coord i (walls (orbit d.val 0)) - coord i (walls (orbit e.val 0))| ≤ r*T
  vel : ∀ i, |coord i (Free.vel (orbit d.val 0)) - coord i (Free.vel (orbit e.val 0))| ≤ r

namespace Physical

theorem normalized (h : Physical T r d e) (ht : 0 < T) (i : Wall) :
    |coord i (Y T d)-coord i (Y T e)| ≤ r := by
  rw [Y,Y,coord_scale,coord_scale,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr ht),
    inv_mul_eq_div,div_le_iff₀ ht]
  exact h.pos i

theorem unit (h : Physical T r d e) (ht : 1 ≤ T) (hr : 0 < r)
    (ha : 0 < a) (hl : 9 ≤ L) (hl' : a*T ≤ L)
    (hd : Free.Above L (walls (orbit d.val 0)))
    (he : Free.Above L (walls (orbit e.val 0))) (i : Wall) :
    |coord i (P d) - coord i (P e)| ≤ r * (1 + 1000/a) := by
  have hh : Free.Close (r*T) (orbit d.val 0) (orbit e.val 0) :=
    ⟨h.pos,fun i => (h.vel i).trans (le_mul_of_one_le_right hr.le ht)⟩
  have hu := Free.unitVel_lip hl (Free.sector _ _) (Free.sector _ _) hd he hh i
  have hx : 1000*Free.tiny L*(r*T) ≤ 1000*r*(1/a) := by
    rw [show 1000*Free.tiny L*(r*T) = 1000*r*(Free.tiny L*T) by ring]
    exact mul_le_mul_of_nonneg_left (tiny_scale ha (zero_lt_one.trans_le ht) hl') (by positivity)
  have hv := h.vel i
  rw [abs_le] at hu hv
  rw [P,P,abs_le,show r*(1+1000/a) = r+1000*r*(1/a) by ring]
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,hx]

theorem near_unit (h : Physical T r d e) (ht : 1 ≤ T) (hr : 0 < r)
    (ha : 0 < a) (hra : r ≤ a) (hm : Free.Above (2*a) (loc c))
    (hRay : RayAt e T (c 0) (c 1) (c 2) (c 3))
    (hd : Free.Above 10 (walls (orbit d.val 0)))
    (he : Free.Above 10 (walls (orbit e.val 0))) (i : Wall) :
    |coord i (P d) - coord i (P e)| ≤ r * (1 + 1000/a) := by
  have ht' := zero_lt_one.trans_le ht
  have he' (i) : 2*a*T ≤ coord i (walls (orbit e.val 0)) := by
    rw [hRay.1,coord_scale,mul_comm (2*a)]
    exact mul_le_mul_of_nonneg_left (hm i) ht'.le
  apply h.unit ht hr ha (L := max 10 (a*T)) (le_trans (by norm_num) (le_max_left _ _)) (le_max_right _ _)
  · intro j
    apply max_le (hd j)
    linarith only [(abs_le.mp (h.pos j)).1,he' j,mul_le_mul_of_nonneg_right hra ht'.le]
  · intro j
    exact max_le (he j) (by linarith only [he' j,mul_pos ha ht'])

end Physical

/-- The uniform radius only uses the compact set. It works at every
scale T ≥ 1 and on every sign sheet, with no numerical cutoff on T. -/
theorem physical_radius (hc : IsCompact C) (hg : ∀ c ∈ C, Good E c) :
    ∃ r : ℝ, 0 < r ∧ ∀ c ∈ C, ∀ {T : ℝ} {e d : Data},
      1 ≤ T → RayAt e T (c 0) (c 1) (c 2) (c 3) →
      Free.Above 10 (walls (orbit e.val 0)) → Free.Above 10 (walls (orbit d.val 0)) →
      height (walls (orbit d.val 0)) = height (walls (orbit e.val 0)) →
      Physical T r d e → Inside c T d ∧ r < J (Y T d) (P d) := by
  obtain ⟨a,ha,hm⟩ := compact_margin hc hg
  obtain ⟨b,hb,hb'⟩ := radius hc hg
  let r := min a (b/(1+1000/a))
  have hr : 0 < r := lt_min ha (by positivity)
  have he : r * (1+1000/a) ≤ b := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hrb : r ≤ b := (le_mul_of_one_le_right hr.le (by
    linarith only [show 0 < 1000/a by positivity] : 1 ≤ 1+1000/a)).trans he
  refine ⟨r,hr,?_⟩
  intro c hc' T e d ht hR hw hd hh hp
  have ht' := zero_lt_one.trans_le ht
  have h₁ (i) : |coord i (Y T d) - coord i (loc c)| ≤ b := by
    rw [←Y_eq ht' hR]
    exact (hp.normalized ht' i).trans hrb
  have h₂ (i) : |coord i (P d) - coord i (wave (c 0))| ≤ b := by
    rw [←P_eq hw hR]
    exact (hp.near_unit ht hr ha (min_le_left _ _) (hm _ hc') hR hd hw i).trans he
  obtain ⟨hreg,hj⟩ := hb' _ hc' _ _ h₁ h₂
  exact ⟨⟨hd,hh.trans (height_eq hR),hreg⟩,hrb.trans_lt hj⟩

end Bianchi32.Central.Final
