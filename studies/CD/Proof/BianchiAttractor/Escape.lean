module
public import BianchiAttractor.Null
public import BianchiAttractor.Lift

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The data whose entire past remains above a fixed positive height
form a compact null set. The power depends on this height. -/

open MeasureTheory

def orbit (y : Vec) := Classical.choose (path_through (stateOf_space y).1)

lemma orbit_path (y : Vec) : Path (orbit y) :=
  (Classical.choose_spec (path_through (stateOf_space y).1)).1

lemma orbit_zero (y : Vec) : orbit y 0 = stateOf y :=
  (Classical.choose_spec (path_through (stateOf_space y).1)).2

lemma orbit_pos (y : Vec) : 0 < orbit y 0 5 := by
  rw [orbit_zero]
  exact (stateOf_space y).2

lemma continuous_orbit (t : ℝ) : Continuous (fun y => orbit y t) := by
  obtain ⟨C,hC,h⟩ := growth t
  rw [Metric.continuous_iff]
  intro y ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuous_iff.mp stateOf_smooth.continuous y _ (div_pos hε hC)
  refine ⟨δ,hδ,fun z hz => ?_⟩
  apply (h _ _ (orbit_path z) (orbit_path y)).trans_lt
  rw [orbit_zero,orbit_zero,mul_comm]
  exact (lt_div_iff₀ hC).mp (hh z hz)

def trapped (ε : ℝ) : Set Vec := {y | ∀ t ≥ 0, ε ≤ orbit y t 5}

lemma closed_trapped (ε : ℝ) : IsClosed (trapped ε) := by
  have he : trapped ε = ⋂ t ∈ Ici (0:ℝ), {y | ε ≤ orbit y t 5} := by
    ext y
    simp [trapped]
  rw [he]
  exact isClosed_biInter fun t _ => isClosed_le continuous_const
    ((continuous_apply _).comp (continuous_orbit t))

variable {ε : ℝ} (m : ℕ)

lemma trapped_above {y : Vec} (hy : y ∈ spread m ⁻¹' trapped ε) : ε ≤ point m y 5 := by
  have hh : ε ≤ orbit (spread m y) 0 5 := hy 0 le_rfl
  rwa [orbit_zero] at hh

lemma compact_upstairs (he : 0 < ε) : IsCompact (spread m ⁻¹' trapped ε) := by
  refine (isCompact_closedBall (0 : Vec) (1+2/ε)).of_isClosed_subset
    ((closed_trapped ε).preimage (spread_smooth m).continuous) ?_
  intro y hy
  have ha := trapped_above m hy
  have hp := he.trans_le ha
  have hr : ratios (point m y) = spread m y := ratios_stateOf _
  have bound (i : Fin 6) : |point m y i / point m y 5| ≤ 2/ε := by
    rw [abs_div,abs_of_pos hp]
    exact div_le_div₀ (by norm_num) (coord _ (point_mem m y) i) he ha
  have hb (i : Fin 4) : |spread m y i| ≤ 2/ε := by
    rw [← hr]
    fin_cases i
    · exact bound 1
    · exact bound 3
    · exact bound 4
    · exact bound 2
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  by_cases hi : i = 3
  · subst i
    have hh : |y 3^(m+1)| ≤ 2/ε := hb 3
    rw [abs_pow] at hh
    rcases le_total 1 |y 3| with hu|hu
    · exact ((le_self_pow₀ hu (Nat.succ_ne_zero m)).trans hh).trans (by linarith)
    · linarith [show (0:ℝ) < 2/ε by positivity]
  have hi' : spread m y i = y i := by fin_cases i <;> first | rfl | exact (hi rfl).elim
  rw [← hi']
  linarith [hb i]

lemma forward_upstairs (ε : ℝ) : forward (lifted m) (spread m ⁻¹' trapped ε) := by
  intro y hy
  let g := orbit (spread m y)
  have hg := orbit_path (spread m y)
  obtain ⟨f,h0,hf,hp⟩ := lift_path (m := m) (y := y) hg (orbit_zero _)
  refine ⟨f,h0,hf,?_⟩
  intro t ht u hu
  have he : orbit (spread m (f t)) = fun s => g (t+s) := by
    apply (orbit_path _).ode.unique (hg.shift t).ode (t := 0)
    rw [orbit_zero,add_zero]
    exact hp t
  rw [he]
  exact hy (t+u) (add_nonneg ht hu)

lemma null_upstairs (he : 0 < ε) (hm : 10 < ((m:ℝ)+1)*ε) :
    volume (spread m ⁻¹' trapped ε) = 0 :=
  null_of_expansion (lifted_smooth m) (compact_upstairs m he) (forward_upstairs m ε) he
    (fun y hy => positive_divergence m y hm (trapped_above m hy))

lemma spread_surjective (hm : Odd (m+1)) : Function.Surjective (spread m) := by
  intro y
  let R := 1+|y 3|
  have hp : 1 ≤ R := by unfold R; linarith [abs_nonneg (y 3)]
  have he := le_self_pow₀ hp (Nat.succ_ne_zero m)
  have hh : y 3 ∈ Icc ((-R)^(m+1)) (R^(m+1)) := by
    rw [hm.neg_pow]
    have hy : |y 3| ≤ R := by unfold R; linarith
    exact abs_le.mp (hy.trans he)
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc (f := fun s : ℝ => s^(m+1))
    (show -R ≤ R by linarith) (by fun_prop) hh
  refine ⟨![y 0,y 1,y 2,s],?_⟩
  ext i
  fin_cases i <;> first | rfl | exact hs

theorem trapped_null (he : 0 < ε) : volume (trapped ε) = 0 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (10/ε)
  have hm : 10 < ((↑(2*n):ℝ)+1)*ε := by
    push_cast
    linarith [(div_lt_iff₀ he).mp hn]
  have h := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    ((spread_smooth (2*n)).differentiable (by simp)).differentiableOn
    (null_upstairs (2*n) he hm)
  rwa [image_preimage_eq _ (spread_surjective (2*n) ⟨n,rfl⟩)] at h

end BianchiAttractor

