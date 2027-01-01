module
public import Transition.CurvedGaussFrame

@[expose] public section
noncomputable section
namespace Transition.Curved
open scoped Matrix

/-! Gauss and Codazzi in the oriented spatial frame. The starting
geometric identities are the Ricci contraction of the spatial connection,
the positive-sign second-form correction and the spatial covariant curl.
We evaluate the complete matrices, including their lower triangles. -/

namespace Gauss

def ricci (q : Jet) (γ : ℝ → Jet) : Mat :=
  Matrix.of fun j k => ∑ i : Fin 3,
    (leg q γ i (fun r => connection r j k i) -
     leg q γ j (fun r => connection r i k i) +
     ∑ l : Fin 3, (connection q j k l * connection q i l i -
       connection q i k l * connection q j l i - bracket q i j l * connection q l k i))

def electricSum (q : Jet) (γ : ℝ → Jet) : Mat :=
  ricci q γ + (∑ i : Fin 3, second q i i) • second q - second q * second q

def covariant (q : Jet) (γ : ℝ → Jet) (i l j : Fin 3) : ℝ :=
  leg q γ i (fun r => second r l j) -
    ∑ k : Fin 3, (connection q i l k * second q k j + connection q i j k * second q l k)

/-- Cyclically adjacent indices implement the oriented epsilon contraction. -/
def magneticSum (q : Jet) (γ : ℝ → Jet) : Mat :=
  Matrix.of fun i j =>
    covariant q γ (i+1) (i+2) j - covariant q γ (i+2) (i+1) j

def connectionTable (q : Jet) (i j k : Fin 3) :=
  let u := q.1 2 / 2
  let w := q.1 3 / 2
  ![!![0, 0, 0; 0, 0, w; 0, -w, 0],
    !![0, u, w; -u, 0, 0; -w, 0, 0],
    !![0, w, -u; -w, 0, 0; u, 0, 0]] i j k

theorem connection_eq (q : Jet) (i j k : Fin 3) :
    connection q i j k = connectionTable q i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [connection, bracket, connectionTable] <;> ring

def ricciTable (q : Jet) : Mat :=
  let Z := q.1 2
  let W := q.1 3
  let α := lapseE q
  let d := -q.2.2 3 / 2 + α * W / 2 - W * Z / 2
  !![-Z^2 / 2 - W^2 / 2, 0, 0;
     0, W^2 / 2 - q.2.2 2 / 2 + α * Z / 2, d;
     0, d, -W^2 / 2 + q.2.2 2 / 2 - α * Z / 2]

variable {q : Jet} {γ : ℝ → Jet}

theorem SpatialAt.ricci_eq (h : SpatialAt q γ) : ricci q γ = ricciTable q := by
  ext i k
  simp only [ricci, Matrix.of_apply, h.leg_connection]
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_succ, connection_eq, connectionTable,
      bracket, variation, ricciTable] <;> ring

theorem SpatialAt.electric_eq (h : SpatialAt q γ) :
    electricSum q γ = matrix (electric q) := by
  rw [electricSum, h.ricci_eq]
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [ricciTable, matrix, second, electric, Fin.sum_univ_succ] <;> ring

theorem SpatialAt.magnetic_eq (h : SpatialAt q γ) :
    magneticSum q γ = matrix (magnetic q) := by
  ext i k
  simp only [magneticSum, Matrix.of_apply, covariant, h.leg_second]
  fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_succ, connection_eq, connectionTable, second, secondE,
      matrix, magnetic, j, Weyl.j, twistE, lapseE] <;> ring

theorem SpatialAt.trace_free (h : SpatialAt q γ) :
    (∑ i, electricSum q γ i i) = 0 ∧ (∑ i, magneticSum q γ i i) = 0 := by
  rw [h.electric_eq, h.magnetic_eq]
  constructor <;> simp [Fin.sum_univ_succ, matrix, electric, magnetic, j, Weyl.j] <;> ring

end Gauss

/-- All eighteen entries agree for every areal jet, including nonzero
twist. The test curve only supplies the prescribed first derivatives. -/
theorem gauss_codazzi (q : Jet) :
    Gauss.electricSum q (Gauss.testCurve q) = matrix (electric q) ∧
    Gauss.magneticSum q (Gauss.testCurve q) = matrix (magnetic q) :=
  ⟨(Gauss.testCurve_spatial q).electric_eq, (Gauss.testCurve_spatial q).magnetic_eq⟩

/-- The spatial twist derivative from the momentum constraint on a
homogeneous interior orbit. -/
theorem Gauss.twistE_state (a : Tilt.Base ℝ) (hC : a.constraint = 0) :
    twistE (state a) = -a.e * (motion a).2.1 := by
  simp [Tilt.Base.constraint, Tilt.dot, Tilt.J] at hC
  change -(a.U 0 * a.U 2 + a.U 1 * a.U 3) * twist a / 2 =
    -a.e * (a.M * twist a)
  linear_combination -twist a * hC

/-- On homogeneous data the first spatial derivative acts by minus e
times the orbit derivative. Only the tangent at the point is used. -/
theorem Gauss.spatial_orbit {A : ℝ → Tilt.Base ℝ} {t : ℝ}
    (hd : HasDerivAt (fun s => state (A s)) (motion (A t)) t)
    (hC : (A t).constraint = 0) :
    SpatialAt (state (A t)) (fun s => state (A (t + s * (-(A t).e)))) := by
  let u := fun s : ℝ => t + s * (-(A t).e)
  have hu : HasDerivAt u (-(A t).e) 0 :=
    (((hasDerivAt_id' 0).mul_const (-(A t).e)).const_add t).congr_deriv (one_mul _)
  have hu₀ : u 0 = t := by simp [u]
  have Hd : HasDerivAt (fun s => state (A s)) (motion (A t)) (u 0) := hu₀.symm ▸ hd
  have H := Hd.scomp 0 hu
  refine ⟨by simp, ?_, ?_⟩
  · intro i
    exact hasDerivAt_pi.mp H.fst i
  · rw [twistE_state _ hC]
    exact H.snd.fst

end Transition.Curved
