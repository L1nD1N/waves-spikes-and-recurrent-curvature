module
public import Transition.JointCompact

@[expose] public section
noncomputable section
namespace Transition.Joint
open Shear Crossover Filter
open scoped Matrix Real Topology

variable {m : ℝ} {b : ℝ → Frame} {κ L z : ℕ → ℝ} {l : Filter ℕ}

theorem jump_zero (h : Basis m b) (hx : Tendsto z l (𝓝[>] 0)) :
    Tendsto (fun i => jumpAt m b (z i)) l (𝓝 (jumpZero m)) := by
  obtain ⟨B,hb⟩ := h.near
  have he := edge_matrix_limit false m
    (hb.incoming hx (tendsto_const_nhds (x := (0:ℝ)) (f := l)))
  rw [reduced_in] at he
  refine he.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hx).1.eventually_lt_const zero_lt_one]
    with i hi
  simp only [eq9,jumpAt,phaseAt,min_eq_right hi.le,localPair]

theorem minus_zero (h : Basis m b) (hL : Tendsto L l atTop)
    (hk : ∀ᶠ i in l, 0 < κ i) (hx : Tendsto (fun i => zin (κ i) (L i)) l (𝓝[>] 0)) :
    Tendsto (fun i => minus m (κ i) (phaseAt (zin (κ i) (L i))) (L i) b) l
      (𝓝 (jumpZero m)) := by
  obtain ⟨B,hb⟩ := h.near
  have hw := windows_of_le h.pos hk hL hL hx (A := 1) zero_le_one
    (Eventually.of_forall (fun i => by simp))
  refine (minus_limit h.pos hb hw).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hx).1.eventually_lt_const zero_lt_one]
    with i hi
  rw [phaseAt,min_eq_right hi.le]

end Transition.Joint
