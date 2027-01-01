module
public import BianchiAttractor.Power
public import BianchiPast.Coordinates

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! A trace identity on the entire lifted space, including the zero sheet.
The term involving the normalization factor is one directional derivative. -/

variable (m : ℕ) (y : Vec)

def axis (i : Fin 4) : Vec := Pi.single i 1

lemma trace_correction (A : Vec →L[ℝ] ℝ) (v : Vec) :
    (∑ i, A (axis i)*v i) = A v := by
  have he : ∑ i, v i • axis i = v := by
    simpa [axis,← Pi.single_smul'] using (Finset.univ_sum_single v)
  calc
    _ = A (∑ i, v i • axis i) := by
      simp only [map_sum,map_smul,smul_eq_mul,mul_comm]
    _ = _ := congrArg _ he

lemma diagonal_entry (i : Fin 4) :
    fderiv ℝ (lifted m) y (axis i) i =
      fderiv ℝ (amp m) y (axis i) * bend m y i +
      ![2-2*amp m y*y 0, 2-8*amp m y*y 1*y 2,
        amp m y*(8*y 1*y 2-y 0), (2-amp m y*(lead y+3*y 0))/((m:ℝ)+1)] i := by
  have h := (lifted_smooth m).differentiable one_ne_zero y
  have h0 := h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y (axis i)) (line_zero y _).symm
  have ha := along (amp m) ((amp_smooth m).differentiable (by simp)) y (axis i)
  have hc := hasDerivAt_pi.mp (line_deriv y (axis i))
  have hl := ((hc 1).const_mul (-2)).mul (hc 2)
  apply (hasDerivAt_pi.mp h0 i).unique
  fin_cases i
  · have hb := (((((hc 0).pow 2).neg.add
      (((power_deriv m y (axis 0)).pow 2).const_mul 6)).sub
        (((hc 2).pow 2).const_mul 4)).sub_const 3)
    convert! ((hc 0).const_mul 2).add (ha.mul hb) using 1
    simp [axis,bend]
    ring
  · have hb := ((hl.const_mul 2).mul (hc 1)).sub ((hc 2).const_mul 4)
    convert! ((hc 1).const_mul 2).add (ha.mul hb) using 1
    simp [axis,bend,lead]
    ring
  · have hb := (((hl.const_mul (-2)).sub (hc 0)).mul (hc 2)).add ((hc 1).const_mul 3)
    convert! (hasDerivAt_const (0:ℝ) (0:ℝ)).add (ha.mul hb) using 1
    simp [axis,bend,lead]
    left; ring
  · have hb := (((hl.neg.sub ((hc 0).const_mul 3)).mul (hc 3)).div_const ((m:ℝ)+1))
    convert! (((hc 3).const_mul 2).div_const ((m:ℝ)+1)).add (ha.mul hb) using 1
    simp [axis,bend,lead]
    ring

theorem divergence_lifted :
    divergence (lifted m) y =
      2*(2-point m y 1) + (2-point m y 0-3*point m y 1)/((m:ℝ)+1) := by
  change (∑ i, fderiv ℝ (lifted m) y (axis i) i) = _
  simp only [diagonal_entry,Finset.sum_add_distrib,trace_correction,bend_amp]
  simp [Fin.sum_univ_four,point_eq]
  ring

theorem positive_divergence {ε : ℝ} (hm : 10 < ((m:ℝ)+1)*ε)
    (hy : ε ≤ point m y 5) : ε < divergence (lifted m) y := by
  have hh := Dpos (point_mem m y)
  unfold D at hh
  have hx := (abs_le.mp (coord _ (point_mem m y) 0)).2
  have hz := (abs_le.mp (coord _ (point_mem m y) 1)).2
  have h : -ε < (2-point m y 0-3*point m y 1)/((m:ℝ)+1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  rw [divergence_lifted]
  linarith

end BianchiAttractor

