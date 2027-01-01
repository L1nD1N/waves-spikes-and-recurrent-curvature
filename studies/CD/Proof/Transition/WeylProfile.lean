module
public import Transition.WeylBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # The finite Taub profile

Write a for P', h for the spatial curvature variable and q for h². The
magnetic diagonal is h times a polynomial M in (a,q). Factoring out h
before taking the limit gives regular coefficients at both Kasner ends.
The first variation uses da, H = δh/h, Y = z² δP and X = zρ/h.
-/

def j (a q : ℝ) : ℝ := (1-a^2-q)/4
def b (a : ℝ) : ℝ := (a-1)/2
def d (a : ℝ) : ℝ := -(a+1)/2

def electric (a q : ℝ) : Triple :=
  (-j a q - q/2, b a*(j a q+d a)+q/2, d a*(j a q+b a)-q/2)

def magnetic (a q : ℝ) : Triple :=
  ((b a-d a)/2, (j a q-2*b a+d a)/2, (b a-j a q)/2)

def dj (a q da H : ℝ) : ℝ := -(a*da+q*H)/2

/-- The extra electric diagonal from the spatial Hessian is (0,Y/2,-Y/2). -/
def de (a q da H Y : ℝ) : Triple :=
  (-dj a q da H - q*H,
   da/2*(j a q+d a) + b a*(dj a q da H-da/2) + q*H + Y/2,
   -da/2*(j a q+b a) + d a*(dj a q da H+da/2) - q*H - Y/2)

/-- The extra magnetic diagonal from the spatial curl is (0,-X/2,X/2)
after removing h. -/
def dm (a q da H X : ℝ) : Triple :=
  H • magnetic a q +
    (da/2, (dj a q da H-3*da/2-X)/2, (da/2-dj a q da H+X)/2)

def F (a q : ℝ) := 8 * (dot (electric a q) (electric a q) -
                              q * dot (magnetic a q) (magnetic a q))
def G (a q : ℝ) := 16 * dot (electric a q) (magnetic a q)
def J (a q : ℝ) :=
  3 * dot (electric a q * electric a q) (magnetic a q) -
    q * dot (magnetic a q * magnetic a q) (magnetic a q)

def DF (a q : ℝ) (u v : Triple) :=
  16 * (dot (electric a q) u - q * dot (magnetic a q) v)
def DG (a q : ℝ) (u v : Triple) :=
  16 * (dot u (magnetic a q) + dot (electric a q) v)
def DJ (a q : ℝ) (u v : Triple) :=
  6 * dot (electric a q * magnetic a q) u +
    3 * dot (electric a q * electric a q - q • (magnetic a q * magnetic a q)) v

theorem K_profile (a h : ℝ) :
    K (electric a (h^2)) (h • magnetic a (h^2)) = F a (h^2) := by
  dsimp [K,F,dot]
  ring

theorem P_profile (a h : ℝ) :
    P (electric a (h^2)) (h • magnetic a (h^2)) = h * G a (h^2) := by
  dsimp [P,G,dot]
  ring

theorem R_profile (a h : ℝ) :
    R (electric a (h^2)) (h • magnetic a (h^2)) = h * J a (h^2) := by
  dsimp [R,J,dot]
  ring

theorem K₁_profile (a h : ℝ) (u v : Triple) :
    K₁ (electric a (h^2)) (h • magnetic a (h^2)) u (h • v) = DF a (h^2) u v := by
  dsimp [K₁,DF,dot]
  ring

theorem P₁_profile (a h : ℝ) (u v : Triple) :
    P₁ (electric a (h^2)) (h • magnetic a (h^2)) u (h • v) =
      h * DG a (h^2) u v := by
  dsimp [P₁,DG,dot]
  ring

theorem R₁_profile (a h : ℝ) (u v : Triple) :
    R₁ (electric a (h^2)) (h • magnetic a (h^2)) u (h • v) =
      h * DJ a (h^2) u v := by
  dsimp [R₁,DJ,dot]
  ring

def dClock (a q da H Y X l : ℝ) : ℝ :=
  DF a q (de a q da H Y) (dm a q da H X) / F a q - l

def dRead (s : Degree) (a q da H Y X : ℝ) : ℝ :=
  let u := de a q da H Y
  let v := dm a q da H X
  rate s (F a q) (G a q) (J a q) (DF a q u v) (DG a q u v) (DJ a q u v)

theorem clock_profile (a h da H Y X l : ℝ) :
    clock (electric a (h^2)) (h • magnetic a (h^2))
      (de a (h^2) da H Y) (h • dm a (h^2) da H X) l =
      dClock a (h^2) da H Y X l := by
  rw [clock, K_profile, K₁_profile, dClock]

theorem first_profile (s : Degree) (a h da H Y X : ℝ) :
    first s (electric a (h^2)) (h • magnetic a (h^2))
      (de a (h^2) da H Y) (h • dm a (h^2) da H X) =
      h * dRead s a (h^2) da H Y X := by
  rw [first, K_profile, P_profile, R_profile, K₁_profile, P₁_profile, R₁_profile]
  cases s <;> dsimp only [dRead, rate] <;> ring

def speed (m T : ℝ) := 1 - m*T
def clockRate (a q m T : ℝ) := dClock a q (-q) (-m*T) 0 0 (-(3+a^2+q))

/-- The signed contrast divided by h. The input direction may already
have been divided by the common mode amplitude. Here p is the longitudinal
variation, so that the variation of log(N⁴) for this mode is -2p. -/
def contrast (s : Degree) (a q m T da H Y X p : ℝ) : ℝ :=
  project (clockRate a q m T) (dRead s a q (-q) (-m*T) 0 0)
    (dClock a q da H Y X (-2*p)) (dRead s a q da H Y X)

/-- The factor h is recovered by the actual projection at fixed curvature. -/
theorem contrast_profile (s : Degree) (a h m T da H Y X p : ℝ) :
    let q := h^2
    let E := electric a q
    let B := h • magnetic a q
    let Et := de a q (-q) (-m*T) 0
    let Bt := h • dm a q (-q) (-m*T) 0
    let u := de a q da H Y
    let v := h • dm a q da H X
    project (clock E B Et Bt (-(3+a^2+q))) (first s E B Et Bt)
      (clock E B u v (-2*p)) (first s E B u v) = h * contrast s a q m T da H Y X p := by
  dsimp only
  rw [clock_profile, first_profile, clock_profile, first_profile]
  unfold contrast clockRate project
  ring

end Transition.Weyl

