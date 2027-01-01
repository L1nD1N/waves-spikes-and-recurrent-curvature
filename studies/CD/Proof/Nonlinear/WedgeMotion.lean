module
public import Nonlinear.WedgeJet

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open BianchiZero BianchiAttractor Transition.Curved Transition.Tilt Filter
open scoped Topology

/-! Identification of both derivative directions in the full chart at a face.
At p = 0 the time variation of α contributes nothing. -/

def node (x d n α p : ℝ) : Node := (![x,2-d,0,0,n,0],α,p)
def faceX (x d : ℝ) := -2*(1+x)/d
def faceW (n d : ℝ) := 2*Real.sqrt 3*n/d

variable {x d n α p : ℝ}

theorem source_node (x d n α p : ℝ) :
    source (node x d n α p) = wall (faceX x d) (faceW n d) := by
  simp [source, node, Repeated.vi, Repeated.tilt, wall, face, VI.N, VI.delta]
  funext i
  fin_cases i <;> simp [VI.U, VI.num, VI.delta, VI.rho, faceX, faceW]
  all_goals by_cases hd : d = 0
  all_goals first | (subst d; simp) | field_simp

theorem jet_node (x d n α p : ℝ) :
    curvatureJet (node x d n α p) = rotated (faceX x d) (faceW n d) α p := by
  simp only [curvatureJet, source_node, wall, rotated]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · simp [signedTwist, node]
  · funext i
    fin_cases i <;> simp [Ehlers.spinRate, Ehlers.turn, Ehlers.spin, Ehlers.T, Ehlers.V,
      face]

theorem admissible_node (x n α p : ℝ) (hd : d ≠ 0) : admissible (node x d n α p) := by
  rw [admissible, source_node]
  simp [Base.e, wall, Repeated.vi, VI.delta, node, hd, sq_pos_of_ne_zero hd]

theorem param_node (x n α : ℝ) (hd : d ≠ 0) :
    fderiv ℝ curvatureJet (node x d n α 0) pVector = spinJet (faceX x d) (faceW n d) ∧
    pClock (node x d n α 0) = 2*α := by
  have hp : HasDerivAt (node x d n α) pVector 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hj := ((jet_smooth (admissible_node x n α 0 hd)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hp
  simp only [Function.comp_def, jet_node] at hj
  exact ⟨hj.unique (spin_jet _ _ α),
    (((correction_smooth _).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      0 hp).unique (clock_jet α)⟩

private def ax (x n t : ℝ) := x + t * (2*n^2*x+8*n^2)
private def ad (d n t : ℝ) := d + t * (2*n^2*d)
private def an (x n t : ℝ) := n + t * (-2*(1-n^2+x)*n)
private def aa (x n α t : ℝ) := α + t * (2*(1+x)*α - 2*Real.sqrt 3*n)

private def path (x d n α t : ℝ) := node (ax x n t) (ad d n t) (an x n t) (aa x n α t) 0

private theorem path_zero (x d n α : ℝ) : path x d n α 0 = node x d n α 0 := by
  simp [path, ax, ad, an, aa]

private theorem linear (v w : ℝ) : HasDerivAt (fun t : ℝ => v + t*w) w 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add v)

private theorem path_deriv (x d n α : ℝ) :
    HasDerivAt (path x d n α) (timeVector (node x d n α 0)) 0 := by
  refine HasDerivAt.prodMk (hasDerivAt_pi.mpr fun i => ?_) (HasDerivAt.prodMk ?_ ?_)
  · fin_cases i <;> simp [node, field, radial]
    · exact linear _ _
    · apply ((linear d (2*n^2*d)).const_sub 2).congr_deriv
      ring
    all_goals try exact hasDerivAt_const _ _
    apply (linear n (-2*(1-n^2+x)*n)).congr_deriv
    ring
  · exact linear _ _
  · simp [node]
    exact hasDerivAt_const _ _

private theorem x_deriv (x n : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t => faceX (ax x n t) (ad d n t)) (-d * (faceW n d)^2) 0 := by
  have h := linear x (2*n^2*x+8*n^2)
  apply ((((h.const_add 1).const_mul (-2)).fun_div (linear d (2*n^2*d))
    (by simpa using hd))).congr_deriv
  simp [faceW, div_pow, mul_pow, Real.sq_sqrt]
  field_simp
  ring

private theorem w_deriv (x n : ℝ) (hd : d ≠ 0) :
    HasDerivAt (fun t => faceW (an x n t) (ad d n t)) (d * faceX x d * faceW n d) 0 := by
  have h := linear n (-2*(1-n^2+x)*n)
  apply ((h.const_mul (2*Real.sqrt 3)).fun_div (linear d (2*n^2*d))
    (by simpa using hd)).congr_deriv
  simp [faceW, faceX]
  field_simp
  ring

theorem time_node (x n α : ℝ) (hd : d ≠ 0) :
    fderiv ℝ curvatureJet (node x d n α 0) (timeVector (node x d n α 0)) =
      timeJet (faceX x d) (faceW n d) d ∧ timeClock (node x d n α 0) = 6 := by
  have hp := path_deriv x d n α
  have hj := ((jet_smooth (admissible_node x n α 0 hd)).differentiableAt
    one_ne_zero).hasFDerivAt
  have hc := ((correction_smooth (node x d n α 0)).differentiableAt one_ne_zero).hasFDerivAt
  rw [← path_zero x d n α] at hj hc
  have hj' := hj.comp_hasDerivAt 0 hp
  have hc' := hc.comp_hasDerivAt 0 hp
  rw [path_zero] at hj' hc'
  simp only [Function.comp_def, path, jet_node, rotated_zero] at hj'
  simp [Function.comp_def, path, correction, node, clockShift, Ehlers.den] at hc'
  refine ⟨hj'.unique (face_deriv (x_deriv x n hd) (w_deriv x n hd)), ?_⟩
  rw [timeClock, source_node, node, hc'.unique (hasDerivAt_const _ _)]
  simp [wall]

theorem factor_node (x n α : ℝ) (hd : d ≠ 0) :
    factor (node x d n α 0) = coefficient (face (faceX x d) (faceW n d))
      (timeJet (faceX x d) (faceW n d) d) (spinJet (faceX x d) (faceW n d)) 6 (2*α) := by
  rw [factor, (time_node x n α hd).1, (time_node x n α hd).2, (param_node x n α hd).1,
    (param_node x n α hd).2, jet_node, rotated_zero]

end Nonlinear.Wedge
