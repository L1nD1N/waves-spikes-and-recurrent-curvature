module
public import Nonlinear.WedgeBase

@[expose] public section
noncomputable section
namespace Nonlinear.Wedge
open Transition Transition.Curved

/-! The limiting face has zero twist and EU = 0. No division by W is used
in differentiating its two free coordinates, including at a Kasner end. -/

def face (X W : ℝ) : Jet := (![X,0,0,W],0,0)

def E (X W : ℝ) := Weyl.electric (1+X) (W^2)
def B (X W : ℝ) := W • Weyl.magnetic (1+X) (W^2)

/-- The off-diagonal entries of both full curvature matrices vanish here. -/
theorem tidal_face (X W : ℝ) :
    tidal (face X W) = ((E X W,0),(B X W,0)) := by
  ext <;> simp [face, tidal, electric, magnetic, j, lapseE, E, B, Weyl.electric,
    Weyl.magnetic, Weyl.b, Weyl.d] <;> ring

theorem scalars_face (X W : ℝ) :
    scalars (face X W) = (Weyl.K (E X W) (B X W), Weyl.P (E X W) (B X W)) := by
  rw [scalars, traces, tidal_face]
  simp [forms, Curved.inner, Weyl.dot, Weyl.K, Weyl.P]

def dj (X W x w : ℝ) := -((1+X)*x + W*w)/2

def dE (X W x w : ℝ) : Weyl.Triple :=
  let a := 1+X
  let j₀ := Weyl.j a (W^2)
  let r := dj X W x w
  (-r-W*w, x/2*(j₀+Weyl.d a)+Weyl.b a*(r-x/2)+W*w,
    -x/2*(j₀+Weyl.b a)+Weyl.d a*(r+x/2)-W*w)

def dB (X W x w : ℝ) : Weyl.Triple :=
  let r := dj X W x w
  w • Weyl.magnetic (1+X) (W^2) + W • (x/2, (r-3*x/2)/2, (x/2-r)/2)

variable {X W : ℝ → ℝ} {x w t : ℝ}

theorem face_deriv (hX : HasDerivAt X x t) (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => face (X s) (W s)) (face x w) t := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · exact hX
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact hW

theorem matrix_derivs (hX : HasDerivAt X x t) (hW : HasDerivAt W w t) :
    HasDerivAt (fun s => E (X s) (W s)) (dE (X t) (W t) x w) t ∧
    HasDerivAt (fun s => B (X s) (W s)) (dB (X t) (W t) x w) t := by
  have ha := hX.const_add 1
  have hb := (ha.sub_const 1).div_const 2
  have hd := (ha.add_const 1).neg.div_const 2
  have hj : HasDerivAt (fun s => Weyl.j (1+X s) ((W s)^2)) (dj (X t) (W t) x w) t := by
    apply ((((ha.pow 2).const_sub 1).fun_sub (hW.pow 2)).div_const 4).congr_deriv
    unfold dj
    ring
  have hs : HasDerivAt (fun s => (W s)^2/2) (W t*w) t := by
    apply ((hW.pow 2).div_const 2).congr_deriv
    ring
  constructor
  · apply ((hj.neg.fun_sub hs).prodMk (((hb.fun_mul (hj.fun_add hd)).fun_add hs).prodMk
      ((hd.fun_mul (hj.fun_add hb)).fun_sub hs))).congr_deriv
    ext <;> dsimp [dE, Weyl.b, Weyl.d]
    ring
  · have hm := ((hb.fun_sub hd).div_const 2).prodMk
      ((((hj.fun_sub (hb.const_mul 2)).fun_add hd).div_const 2).prodMk
        ((hb.fun_sub hj).div_const 2))
    apply (hW.smul hm).congr_deriv
    ext <;> simp [dB, Weyl.magnetic, Weyl.b, Weyl.d] <;> ring

/-- Directional derivative of the full Gauss and Codazzi contractions
on the two-dimensional face. -/
theorem variation_face (X W x w : ℝ) :
    variation (face X W) (face x w) =
      (Weyl.K₁ (E X W) (B X W) (dE X W x w) (dB X W x w),
       Weyl.P₁ (E X W) (B X W) (dE X W x w) (dB X W x w)) := by
  have hX : HasDerivAt (fun s => X+s*x) x 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const x).const_add X
  have hW : HasDerivAt (fun s => W+s*w) w 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add W
  obtain ⟨he,hb⟩ := matrix_derivs hX hW
  have h := (scalars_smooth.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0
    (face_deriv hX hW)
  simp only [Function.comp_def, scalars_face, zero_mul, add_zero] at h
  simpa only [variation, zero_mul, add_zero] using
    h.unique ((Weyl.K_deriv he hb).prodMk (Weyl.P_deriv he hb))

end Nonlinear.Wedge
