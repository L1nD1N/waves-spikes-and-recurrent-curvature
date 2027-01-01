module
public import Bianchi32.OccCuspLine
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory Transport
open scoped ENNReal Real

/-! Compact terminal sets avoiding an arbitrary countable family of
backward angles. The map from line coordinates to position and direction
is smooth even at degenerate pencils. Thus it preserves null sets, with
no inverse-function theorem needed at the angular cut. -/

def centerMap (c : Center) : Vec :=
  let Y := Transport.line (c 0) (c 1) (c 2) (c 3)
  ![Y.m,Y.u,Y.v,c 0]

theorem centerMap_diff : Differentiable ℝ centerMap := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [centerMap,Transport.line,wave,mulW,ray,joint] <;> fun_prop

theorem centerMap_null {E : Set ℝ} (hE : E.Countable) :
    volume (centerMap '' {c : Center | c 1 ∈ E}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    centerMap_diff.differentiableOn
  have : Countable E := hE.to_subtype
  have he : {c : Center | c 1 ∈ E} = ⋃ q : E, {c : Center | c 1 = q.val} := by
    ext c
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨c 1,h⟩,rfl⟩
    · intro h
      obtain ⟨q,hq⟩ := mem_iUnion.mp h
      exact show c 1 ∈ E by rw [show c 1 = q.val from hq]; exact q.property
  rw [he,volume_pi]
  exact measure_iUnion_null (fun q => Measure.pi_hyperplane _ _ _)

def normalizedBox (a B : ℝ) : Set Vec := Icc ![a,a,a,-π] ![B,B,B,π]

def centerBox (B : ℝ) : Set Center :=
  Icc ![-π,-π,0,0] ![π,π,2*B,2*B] ∩ {c | c 2 ≤ c 3}

theorem compact_centerBox (B : ℝ) : IsCompact (centerBox B) :=
  isCompact_Icc.inter_right (isClosed_le (continuous_apply _) (continuous_apply _))

theorem centerMap_eq_iff (c : Center) (x : Vec) :
    centerMap c = x ↔ c 0 = x 3 ∧ Transport.line (c 0) (c 1) (c 2) (c 3) =
      ⟨x 0,x 1,x 2⟩ := by
  constructor
  · intro h
    subst x
    exact ⟨rfl,rfl⟩
  · rintro ⟨hp,he⟩
    unfold centerMap
    rw [he]
    ext i
    fin_cases i <;> first | rfl | exact hp

variable {E : Set ℝ} {a B : ℝ} {x : Vec} {c : Center}

theorem center_of_normalized (ha : 0 < a) (hx : x ∈ normalizedBox a B) :
    ∃ c ∈ centerBox B, centerMap c = x := by
  let Y : W := ⟨x 0,x 1,x 2⟩
  have hm : 0 < Y.m := ha.trans_le (hx.1 0)
  have hu : 0 < Y.u := ha.trans_le (hx.1 1)
  have hv : 0 < Y.v := ha.trans_le (hx.1 2)
  have hh : height Y ≤ 2*B := by
    have hm' : Y.m ≤ B := hx.2 0
    have hu' : Y.u ≤ B := hx.2 1
    have hv' : Y.v ≤ B := hx.2 2
    unfold height
    linarith
  obtain ⟨q,hq,l,hl,hl',he⟩ := line_of_interior hm hu hv (x 3)
  refine ⟨![x 3,q,l,height Y],⟨⟨?_,?_⟩,hl'.le⟩,(centerMap_eq_iff _ _).mpr ⟨rfl,he⟩⟩
  · intro i
    fin_cases i
    · exact hx.1 3
    · exact hq.1.le
    · exact hl.le
    · exact (hl.trans hl').le
  · intro i
    fin_cases i
    · exact hx.2 3
    · exact hq.2
    · exact hl'.le.trans hh
    · exact hh

theorem center_good (ha : 0 < a) (hc : c ∈ centerBox B)
    (hx : centerMap c ∈ normalizedBox a B) (hq : c 1 ∉ E) :
    Good E c := by
  let Y := Transport.line (c 0) (c 1) (c 2) (c 3)
  have hm : 0 < Y.m := ha.trans_le (hx.1 0)
  have hu : 0 < Y.u := ha.trans_le (hx.1 1)
  have hv : 0 < Y.v := ha.trans_le (hx.1 2)
  have hh := strict_line (show 0 ≤ c 2 from hc.1.1 2) hc.2
    (chamber_timelike Y hm.le hu hv.le)
  exact ⟨hq,hh.1,hh.2,hm,hu,hv⟩

/-- On a fixed compact interior box, delete one open set with arbitrary
volume budget. Every remaining normalized state has a center in the same
compact admissible family, for either sign of the physical shear. -/
theorem compact_exclusion (hE : E.Countable) (ha : 0 < a) (B : ℝ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (U : Set Vec) (C : Set Center), IsOpen U ∧ volume U < ε ∧
      IsCompact C ∧ (∀ c ∈ C, Good E c) ∧
      ∀ x ∈ normalizedBox a B, x ∉ U → ∃ c ∈ C, centerMap c = x := by
  obtain ⟨U,hU,ho,hv⟩ := (centerMap '' {c : Center | c 1 ∈ E}).exists_isOpen_lt_of_lt
    (μ := volume) ε (by rwa [centerMap_null hE])
  let C := centerBox B ∩ centerMap ⁻¹' (normalizedBox a B \ U)
  have hc : IsCompact C :=
    (compact_centerBox B).inter_right
      ((isClosed_Icc.sdiff ho).preimage centerMap_diff.continuous)
  refine ⟨U,C,ho,hv,hc,?_,?_⟩
  · intro c h
    exact center_good ha h.1 h.2.1 (fun hq => h.2.2 (hU ⟨c,hq,rfl⟩))
  · intro x hx hn
    obtain ⟨c,hc',he⟩ := center_of_normalized ha hx
    exact ⟨c,⟨hc',show centerMap c ∈ normalizedBox a B \ U by rw [he]; exact ⟨hx,hn⟩⟩,he⟩

end Bianchi32.Occ
