module
public import Bianchi32.OccInteger

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

theorem escape_bound {x : Vec} (hx : x ∈ positiveData)
    (hh : ∀ᶠ n : ℕ in atTop, Sclock x n < 3 * Real.log (2+n:ℝ)) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → t ≤ B + total (orbit x t) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨N + 9 * Real.log 18,?_⟩
  intro t ht
  let j := N + ⌈t⌉₊
  have he : (j:ℝ) = (N:ℝ) + (⌈t⌉₊:ℝ) := Nat.cast_add _ _
  have hlo : t ≤ (j:ℝ) := by linarith only [he,Nat.le_ceil t,Nat.cast_nonneg (α := ℝ) N]
  have hhi : (j:ℝ) ≤ N+t+1 := by linarith only [he,Nat.ceil_lt_add_one ht]
  have hu := Real.log_le_sub_one_of_pos (show 0 < (2+(j:ℝ))/18 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at hu
  linarith only [(mono_S x hlo).trans_lt (hN j (Nat.le_add_right _ _)),
    hu,hhi,(clock_bounds hx ht).1,ht,Nat.cast_nonneg (α := ℝ) N]

def selected (D : Set Vec) (A : ℝ) : Set Vec :=
  {x | x ∈ D ∧ ∀ t : ℝ, 0 ≤ t → t ≤ A + total (orbit x t) ∧
     1+I (orbit x t) ≤ A * Real.exp (Sclock x t)}

theorem compact_selected {D : Set Vec} (hd : D ⊆ positiveData) (hc : IsCompact D) (A : ℝ) :
    IsCompact (selected D A) := by
  let F (t : ℝ) : Set D := {x | t ≤ A + total (orbit x.val t) ∧
     1+I (orbit x.val t) ≤ A * Real.exp (Sclock x.val t)}
  have hf (t : ℝ) : IsClosed (F t) := by
    exact (isClosed_le continuous_const (continuous_const.add
      (cont_total hd t).domRestrict)).inter
        (isClosed_le (continuous_const.add (cont_I hd t).domRestrict)
          (continuous_const.mul
            (((continuous_Sclock t).comp continuous_subtype_val).rexp)))
  have he : selected D A = Subtype.val '' (⋂ t ∈ Ici (0:ℝ), F t) := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨⟨x,hx⟩,mem_iInter₂.mpr h,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.property,fun t ht => mem_iInter₂.mp hx t ht⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hc
  rw [he]
  exact ((isClosed_biInter fun t _ => hf t).isCompact).image continuous_subtype_val

theorem exists_window {O : Set Data} (ho : IsOpen O) (hn : O.Nonempty) :
    Nonempty (Window O) := by
  obtain ⟨D,C,hc,ho',hp,hf,hC,h0⟩ := seed ho hn
  have hd : D ⊆ positiveData := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := ho' hx
    exact y.property
  have hae : D ≤ᵐ[μ] ⋃ n : ℕ, selected D (C+n) := by
    filter_upwards [ae_control hd hC hc.measurableSet h0] with x h hx
    obtain ⟨hclock,htiny⟩ := h hx
    obtain ⟨B,hB⟩ := escape_bound (hd hx) hclock
    obtain ⟨E,_,hE⟩ := support_growth ⟨x,hd hx⟩ htiny
    obtain ⟨n,hn⟩ := exists_nat_gt (max B E)
    obtain ⟨hb,he⟩ := max_lt_iff.mp hn
    refine mem_iUnion.mpr ⟨n,hx,fun t ht => ⟨?_,?_⟩⟩
    · linarith [hB t ht]
    · exact (hE t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have he : ∃ n : ℕ, 0 < μ (selected D (C+n)) := by
    by_contra! h
    exact hp.not_ge ((measure_mono_ae hae).trans_eq
      (measure_iUnion_null (fun n => nonpos_iff_eq_zero.mp (h n))))
  obtain ⟨n,h⟩ := he
  have hsub : selected D (C+n) ⊆ D := fun _ h => h.1
  refine ⟨selected D (C+n), C+n, compact_selected hd hc _,hsub.trans ho',h,
    (measure_mono hsub).trans_lt hf, ?_, ?_,fun _ hx t ht => (hx.2 t ht).1,
    fun _ hx t ht => (hx.2 t ht).2⟩
  · linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro x hx
    exact (h0 x hx.1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

end Bianchi32.Occ
