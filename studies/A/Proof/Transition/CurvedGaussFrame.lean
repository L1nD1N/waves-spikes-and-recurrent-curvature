module
public import Transition.CurvedGaussBase

@[expose] public section
noncomputable section
namespace Transition.Curved.Gauss
open scoped Matrix

/-! Spatial frame data for the Gauss and Codazzi sums. The frame
indices 0,1,2 denote the spatial legs 1,2,3. We compute derivatives
along any curve with the given spatial jet at its origin. -/

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

def twistE (q : Jet) := -(q.1 0 * q.1 2 + q.1 1 * q.1 3) * q.2.1 / 2

structure SpatialAt (q : Jet) (γ : ℝ → Jet) : Prop where
  point : γ 0 = q
  shear : ∀ i, HasDerivAt (fun s => (γ s).1 i) (q.2.2 i) 0
  twist : HasDerivAt (fun s => (γ s).2.1) (twistE q) 0

def testCurve (q : Jet) (s : ℝ) : Jet :=
  (fun i => q.1 i + s * q.2.2 i, q.2.1 + s * twistE q, q.2.2)

theorem testCurve_spatial (q : Jet) : SpatialAt q (testCurve q) := by
  refine ⟨by simp [testCurve], ?_, ?_⟩
  · intro i
    exact (((hasDerivAt_id' (0 : ℝ)).mul_const (q.2.2 i)).const_add (q.1 i)).congr_deriv (one_mul _)
  · exact (((hasDerivAt_id' (0 : ℝ)).mul_const (twistE q)).const_add q.2.1).congr_deriv (one_mul _)

/-- Lapse times the spatial frame brackets, with output leg last. -/
def bracket (q : Jet) (i j k : Fin 3) :=
  let u := q.1 2 / 2
  let W := q.1 3
  ![!![0, 0, 0; 0, -u, 0; 0, -W, u],
    !![0, u, 0; 0, 0, 0; 0, 0, 0],
    !![0, W, -u; 0, 0, 0; 0, 0, 0]] i j k

/-- The spatial Koszul formula with output leg last. -/
def connection (q : Jet) (i j k : Fin 3) :=
  (bracket q i j k - bracket q j k i + bracket q k i j) / 2

/-- Lapse times the positive-sign second form. -/
def second (q : Jet) : Mat :=
  !![j q, 0, -q.2.1 / 2;
     0, q.1 0 / 2, q.1 1 / 2;
     -q.2.1 / 2, q.1 1 / 2, -1 - q.1 0 / 2]

def jE (q : Jet) :=
  -((1 + q.1 0) * q.2.2 0 + q.1 1 * q.2.2 1 + q.1 2 * q.2.2 2 +
     q.1 3 * q.2.2 3 + q.2.1 * twistE q) / 2

def secondE (q : Jet) : Mat :=
  !![jE q, 0, -twistE q / 2;
     0, q.2.2 0 / 2, q.2.2 1 / 2;
     -twistE q / 2, q.2.2 1 / 2, -q.2.2 0 / 2]

/-- Brackets and connections are linear in the shear. -/
def variation (q : Jet) : Jet := (q.2.2, 0, 0)

variable {q : Jet} {γ : ℝ → Jet}

theorem SpatialAt.d_bracket (h : SpatialAt q γ) (i j k : Fin 3) :
    HasDerivAt (fun s => bracket (γ s) i j k) (bracket (variation q) i j k) 0 := by
  have hz := (h.shear 2).div_const 2
  have hw := h.shear 3
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first | exact hasDerivAt_const _ (0 : ℝ) | exact hz | exact hz.neg | exact hw | exact hw.neg

theorem SpatialAt.d_connection (h : SpatialAt q γ) (i j k : Fin 3) :
    HasDerivAt (fun s => connection (γ s) i j k) (connection (variation q) i j k) 0 :=
  (((h.d_bracket i j k).fun_sub (h.d_bracket j k i)).fun_add (h.d_bracket k i j)).div_const 2

theorem SpatialAt.d_j (h : SpatialAt q γ) :
    HasDerivAt (fun s => j (γ s)) (jE q) 0 := by
  have ha := (((((h.shear 0).const_add 1).pow 2).const_sub 1).fun_sub
    ((h.shear 3).pow 2)).div_const 4
  have hb := ((((h.shear 1).pow 2).fun_add ((h.shear 2).pow 2)).fun_add
    (h.twist.pow 2)).div_const 4
  apply (ha.fun_sub hb).congr_deriv
  rw [h.point]
  unfold jE
  ring

theorem SpatialAt.d_second (h : SpatialAt q γ) (i k : Fin 3) :
    HasDerivAt (fun s => second (γ s) i k) (secondE q i k) 0 := by
  have hd : HasDerivAt (fun s => -1 - (γ s).1 0 / 2) (-q.2.2 0 / 2) 0 := by
    apply (((h.shear 0).div_const 2).const_sub (-1)).congr_deriv
    ring
  fin_cases i <;> fin_cases k <;>
    first | exact hasDerivAt_const _ (0 : ℝ) | exact h.d_j | exact h.twist.neg.div_const 2
          | exact (h.shear 0).div_const 2 | exact (h.shear 1).div_const 2 | exact hd

/-- Differentiating a coefficient with one inverse power of the lapse.
The two symmetry legs have zero scalar derivative. -/
def leg (q : Jet) (γ : ℝ → Jet) (i : Fin 3) (f : Jet → ℝ) :=
  if i = 0 then deriv (fun s => f (γ s)) 0 - lapseE q * f q else 0

/-- On the first leg the lapse correction is the quotient rule.
Here n is the lapse along the spatial curve. -/
theorem SpatialAt.leg_scale (h : SpatialAt q γ) {n : ℝ → ℝ}
    (hn : n 0 ≠ 0) (dn : HasDerivAt n (lapseE q * n 0) 0)
    {f : Jet → ℝ} {d : ℝ} (df : HasDerivAt (fun s => f (γ s)) d 0) :
    n 0 * deriv (fun s => f (γ s) / n s) 0 = leg q γ 0 f := by
  rw [leg, ite_eq_left rfl, df.deriv, (df.fun_div dn hn).deriv, h.point]
  field_simp

theorem SpatialAt.leg_connection (h : SpatialAt q γ) (i j k l : Fin 3) :
    leg q γ i (fun r => connection r j k l) =
      if i = 0 then connection (variation q) j k l - lapseE q * connection q j k l else 0 := by
  rw [leg, (h.d_connection j k l).deriv]

theorem SpatialAt.leg_second (h : SpatialAt q γ) (i j k : Fin 3) :
    leg q γ i (fun r => second r j k) =
      if i = 0 then secondE q j k - lapseE q * second q j k else 0 := by
  rw [leg, (h.d_second j k).deriv]

end Transition.Curved.Gauss
