module
public import Bianchi32.Aiming
public import Bianchi32.Bridge

@[expose] public section
noncomputable section
namespace Bianchi32.Aim
open BianchiZero BianchiPast BianchiAttractor Set Filter Lane
open scoped Topology

/-! Continuity and uniform approximation on the final free flight.
The comparison hypothesis concerns interior controls only. It never
assumes a visit to a fixed finite cut, let alone simultaneous activation. -/

def tracks (d : Data) (q p δ T ε : ℝ) : Prop :=
  let w := orbit d.val 0
  |mm w/T - (pos q p δ).m| < ε ∧ |vv w/T - (pos q p δ).v| < ε ∧
  |frame.slope w - dirM p| < ε ∧ |curve.slope w - dirV p| < ε

def Approximable (O : Set Data) (q : ℝ) : Prop :=
  ∃ a b : ℝ, a < focus q ∧ focus q < b ∧
    ∀ l ∈ Ioo a (focus q), ∀ r ∈ Ioo (focus q) b,
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∀ K : ℝ,
        ∃ T : ℝ, 0 < T ∧ K < T ∧
        ∃ f : Icc l r → Data, Continuous f ∧ ∀ p : Icc l r,
          (∃ x ∈ O, ∃ t : ℝ, N < t ∧ (f p).val = ratios (orbit x.val t)) ∧
          tracks (f p) q p.val δ T ε

/-- Input proved analytically in the manuscript using the limiting
pencil, tessellation, exceptional set and finite propagation. It is
stated as a hypothesis, with the interval and the translation free. -/
def FinalLegs : Prop :=
  ∀ O : Set Data, IsOpen O → O.Nonempty →
    ∃ a b c d t l r : ℝ, a*d-b*c=1 ∧ 0 < c ∧ l < a/c ∧ a/c < r ∧
      ∀ᶠ k : ℕ in atTop, forward a b c d t k ∈ Ioo l r →
        preimage t k < -2 → Approximable O (preimage t k)

variable {d : Data} {q p δ T ε : ℝ}

theorem close_start (h : tracks d q p δ T ε) (hp : rangeOK p) (hd : 0 < δ)
    (ht : 0 < T) (he : edge/T < ε) (he' : ε < δ/20) (hs : ε < 1/100) :
    start (orbit d.val 0) := by
  obtain ⟨hm,hv,h1,h3⟩ := h
  obtain ⟨hm',hv'⟩ := margins q p δ hp hd
  obtain ⟨_,_,_,_,ha,hb⟩ := incidence p hp
  refine ⟨(div_lt_div_iff_of_pos_right ht).mp ?_,(div_lt_div_iff_of_pos_right ht).mp ?_,?_,?_⟩
  · linarith only [hm', (abs_lt.mp hm).1, he, he', hd]
  · linarith only [hv', (abs_lt.mp hv).1, he, he', hd]
  · linarith only [(abs_lt.mp h1).2, ha, hs]
  · linarith only [(abs_lt.mp h3).2, hb, hs]

theorem close_left (h : tracks d q p δ T ε) (ht : 0 < T) (he : edge/T < ε)
    (he' : ε < δ/20)
    (hm : (pos q p δ).m < δ) (hv : 20*δ < (pos q p δ).v) :
    16*(mm (orbit d.val 0) - edge) < vv (orbit d.val 0) - edge := by
  have hedge : 0 ≤ edge/T := div_nonneg
    (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) ht.le
  apply (div_lt_div_iff_of_pos_right ht).mp
  rw [mul_div_assoc,sub_div,sub_div]
  linarith only [(abs_lt.mp h.1).2,(abs_lt.mp h.2.1).1,hm,hv,he,he',hedge]

theorem close_right (h : tracks d q p δ T ε) (ht : 0 < T) (he : edge/T < ε)
    (he' : ε < δ/20)
    (hv : (pos q p δ).v < δ) (hm : 20*δ < (pos q p δ).m) :
    16*(vv (orbit d.val 0) - edge) < mm (orbit d.val 0) - edge := by
  have hedge : 0 ≤ edge/T := div_nonneg
    (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) ht.le
  apply (div_lt_div_iff_of_pos_right ht).mp
  rw [mul_div_assoc,sub_div,sub_div]
  linarith only [(abs_lt.mp h.1).1,(abs_lt.mp h.2.1).2,hm,hv,he,he',hedge]

theorem access_of_legs (H : FinalLegs) : Access := by
  intro O ho hn N
  obtain ⟨a,b,c,d,t,l,r,he,hc,hl,hr,hk⟩ := H O ho hn
  obtain ⟨k,⟨hf,hq,hu,hv⟩,hp⟩ := ((target a b c d t l r he hc hl hr).and hk).exists
  let q := preimage t k
  obtain ⟨A,B,hA,hB,ha⟩ := hp hf hq
  obtain ⟨u,hu₁,hu₂⟩ := exists_between (max_lt hA hu)
  obtain ⟨v,hv₁,hv₂⟩ := exists_between (lt_min hB hv)
  have hlo : rangeOK u := ⟨(max_lt_iff.mp hu₁).2.le,hu₂.le.trans hv.le⟩
  have hhi : rangeOK v := ⟨hu.le.trans hv₁.le,(lt_min_iff.mp hv₂).2.le⟩
  have hlanes : ∀ p ∈ Icc u v, rangeOK p := fun p h =>
    Icc_subset_Icc hlo.1 hhi.2 h
  obtain ⟨δ₀,hδ₀,Hδ⟩ := ha u ⟨(max_lt_iff.mp hu₁).1,hu₂⟩ v ⟨hv₁,(lt_min_iff.mp hv₂).1⟩
  have hleft := (order q u hq hlo).1.mpr hu₂
  have hright := (order q v hq hhi).2.mpr hv₁
  obtain ⟨δ,hδ,hh⟩ := exists_between (lt_min hδ₀ (lt_min
    (show 0 < (hitV q u-hitM q u)/40 by linarith)
    (show 0 < (hitM q v-hitV q v)/40 by linarith)))
  obtain ⟨hδ',h1,h2⟩ := (show δ < δ₀ ∧ δ < (hitV q u-hitM q u)/40 ∧
      δ < (hitM q v-hitV q v)/40 by simpa only [lt_min_iff] using hh)
  obtain ⟨hm₁,hv₁',hv₂',hm₂⟩ := opposite q u v δ hlo hhi hδ (by linarith) (by linarith)
  obtain ⟨ε,hε,hε'⟩ := exists_between
    (lt_min (show 0 < δ/20 by positivity) (show (0:ℝ) < 1/100 by norm_num))
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp hε'
  obtain ⟨T,ht,hT,f,hf',hw⟩ := Hδ δ ⟨hδ,hδ'⟩ ε hε N ((edge+8*N)/ε)
  have heN : (edge+8*N)/T < ε :=
    (div_lt_iff₀ ht).mpr (by linarith [(div_lt_iff₀ hε).mp hT])
  have he' : edge/T < ε :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right (by simp) ht.le) heN
  have hstart : ∀ p : Icc u v, start (orbit (f p).val 0) := fun p =>
    close_start (hw p).2 (hlanes p.val p.property) hδ ht he' he₁ he₂
  let g : Icc u v → Incoming := fun p => ⟨f p,hstart p⟩
  have hg : Continuous g := hf'.subtype_mk hstart
  have : PreconnectedSpace (Icc u v) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have huv := (hu₂.trans hv₁).le
  let L : Icc u v := ⟨u,left_mem_Icc.mpr huv⟩
  let R : Icc u v := ⟨v,right_mem_Icc.mpr huv⟩
  refine ⟨range g,isPreconnected_range hg,?_,⟨g L,mem_range_self L,?_⟩,
    ⟨g R,mem_range_self R,?_⟩⟩
  · rintro _ ⟨p,rfl⟩
    refine ⟨(hw p).1,?_⟩
    change 8*(N:ℝ) < min (mm (orbit (f p).val 0)) (vv (orbit (f p).val 0)) - edge
    rw [lt_sub_iff_add_lt,add_comm]
    obtain ⟨hm,hv⟩ := margins q p.val δ (hlanes p.val p.property) hδ
    apply lt_min <;> apply (div_lt_div_iff_of_pos_right ht).mp
    · linarith only [hm,heN,he₁,hδ,(abs_lt.mp (hw p).2.1).1]
    · linarith only [hv,heN,he₁,hδ,(abs_lt.mp (hw p).2.2.1).1]
  · exact close_left (hw L).2 ht he' he₁ hm₁ hv₁'
  · exact close_right (hw R).2 ht he' he₁ hv₂' hm₂

/-- The formal conclusion still depends on the finite-flight comparison
and availability of asymptotic families, explicitly in FinalLegs. -/
theorem conclusion_of_legs (H : FinalLegs) :
    (IsGδ (repeats (1/16)) ∧ Dense (repeats (1/16)) ∧ repeats (1/16) ∈ residual Data) ∧
    {d : Data | ∃ q ∈ omegaSet (orbit d.val), q ∈ mixedR1N ∧ 1/16 ≤ strength q} ∈
      residual Data ∧ ¬ BaireInclusion :=
  conclusion_of_access (access_of_legs H)

end Bianchi32.Aim
