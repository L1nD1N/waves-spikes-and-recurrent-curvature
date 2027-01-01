module
public import Bianchi32.ScatterPair
public import Bianchi32.TrueCurve

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free
open BianchiPast (Sector Path)
open scoped Topology

/-! A common hyperbolic normal form for all three active walls.
Here N is the square of the active amplitude. At the curvature wall,
divide both the normal velocity and the amplitude by x+4. The resulting
normal speed f, transverse variable z and squared energy g obey
  f' = b N + ef,  z' = ez,  N' = -2 b f N + en,  g' = eg.
Every displayed error contains a remote potential. At N > 0 the
logarithmic rate el will be used to compute the hyperbolic phase. -/

def width (q : State) := q 0 + 4
def radius (q : State) := q 0^2 / 4 + q 4^2

def b : Wall → State → ℝ
  | .curvature, q => width q
  | _, _ => 1

def alpha : Wall → ℝ
  | .curvature => 1/2
  | _ => 0

def beta : Wall → ℝ
  | .curvature => 3
  | _ => 1

def f : Wall → State → ℝ
  | .curvature, q => 2 - 6 * (width q)⁻¹
  | i, q => coord i (vel q)

def z : Wall → State → ℝ
  | .frame1, q => q 0
  | .frame3, q => q 1
  | .curvature, q => (q 1 - 2) * (width q)⁻¹

def N : Wall → State → ℝ
  | .frame1, q => 12 * q 2^2
  | .frame3, q => 12 * Bsq q
  | .curvature, q => 12 * q 4^2 * ((width q)⁻¹)^2

def g (i : Wall) (q : State) := f i q ^ 2 + N i q
def k (i : Wall) (q : State) := Real.sqrt (g i q)
def ampN (i : Wall) (q : State) := Real.sqrt (N i q)
def phase (i : Wall) (q : State) := Real.arsinh (f i q / ampN i q)
def logN (i : Wall) (q : State) := -Real.log (ampN i q)

def widthErr (q : State) := 2*q 5^2*(q 0+3)-6*Bsq q

def ef : Wall → State → ℝ
  | .frame1, q => 2*radial q*f .frame1 q - 6*Bsq q
  | .frame3, q => 2*radial q*f .frame3 q - 6*q 2^2 - 12*radial q + 3*q 5^2
  | .curvature, q => 6*widthErr q*((width q)⁻¹)^2

def ez : Wall → State → ℝ
  | .frame1, q => 2*radial q*q 0 - 6*Bsq q + 6*q 5^2 + 8*q 4^2
  | .frame3, q => 2*radial q*q 1 + 6*q 2^2 - 4*q 4^2 - 3*q 5^2
  | .curvature, q =>
    ((6*q 2^2+q 5^2)*width q + (q 1-2)*(6*Bsq q+2*q 5^2))*((width q)⁻¹)^2

def el0 : Wall → State → ℝ
  | .frame1, q => -2*radial q
  | .frame3, q => -2*radial q + 2*ee q
  | .curvature, q => -(6*Bsq q+2*q 5^2)*(width q)⁻¹

def el : Wall → State → ℝ
  | .curvature, q => el0 .curvature q + (3/2)*q 0*Bsq q*(radius q)⁻¹
  | i, q => el0 i q

def en : Wall → State → ℝ
  | .curvature, q => -2*N .curvature q*el0 .curvature q -
    36*q 0*q 5^2*((width q)⁻¹)^2
  | i, q => -2*N i q*el0 i q

def eg (i : Wall) (q : State) := 2*f i q*ef i q + en i q

variable {q : State} {u : ℝ → State} {s : ℝ}

theorem widths (h : Sector q) : 2 ≤ width q ∧ width q ≤ 6 := by
  have hh := abs_le.mp (BianchiPast.coord _ h.1 0)
  unfold width
  constructor <;> linarith

theorem width_pos (h : Sector q) : 0 < width q := by linarith [(widths h).1]

theorem radius_eq (h : Sector q) : radius q = ss q^2 := by
  have hh := congrArg (fun x : ℝ => x^2) (mixed h.1 h.2.1)
  unfold radius
  linear_combination -hh/4 + ss q^2 * hsq h.2.1 - s_norm h.2.1

theorem radius_factor (h : Sector q) : q 4 ^ 2 = radius q * ee q := by
  rw [radius_eq h,s_norm h.2.1]

theorem curvature_velocity (h : Sector q) :
    f .curvature q = 2 * (1+q 0) / width q := by
  have hp := width_pos h
  rw [f]
  field_simp
  unfold width
  ring

theorem normalization (i : Wall) (h : Sector q) :
    b i q * (1-alpha i*f i q) = beta i := by
  cases i with
  | frame1 | frame3 => simp [b,alpha,beta]
  | curvature =>
    have hp := width_pos h
    rw [b,alpha,beta,f]
    field_simp
    ring

theorem en_eq (i : Wall) (h : Sector q) (hr : i = .curvature → 0 < radius q) :
    en i q = -2*N i q*el i q := by
  cases i with
  | frame1 | frame3 => rfl
  | curvature =>
    have hp := hr rfl
    rw [en,el,N,radius_factor h,(exact_potentials h).2.2.2.1]
    field_simp
    ring

theorem f_deriv (i : Wall) (d : Data) (s : ℝ) :
    let q := orbit d.val s
    HasDerivAt (fun t => f i (orbit d.val t)) (b i q*N i q + ef i q) s := by
  intro q
  cases i with
  | frame1 =>
    convert! Free.vel_deriv .frame1 d s using 1
    simp only [q,coord,accel,f,b,N,ef]
    ring
  | frame3 =>
    convert! Free.vel_deriv .frame3 d s using 1
    simp only [q,coord,accel,f,b,N,ef]
    ring
  | curvature =>
    have hp := width_pos (sector d s)
    have hw : HasDerivAt (fun t => width (orbit d.val t)) (field q 0) s :=
      ((orbit_path d.val).at_i s 0).add_const 4
    convert! (((hw.inv hp.ne').const_mul 6).const_sub 2) using 1
    simp only [q,b,N,ef]
    field_simp
    simp [width,widthErr,field,radial,Bsq]
    ring

theorem z_deriv (i : Wall) (d : Data) (s : ℝ) :
    HasDerivAt (fun t => z i (orbit d.val t)) (ez i (orbit d.val s)) s := by
  cases i with
  | frame1 =>
    convert! (orbit_path d.val).at_i s 0 using 1
    simp [ez,field,Bsq]
    ring
  | frame3 =>
    convert! (orbit_path d.val).at_i s 1 using 1
  | curvature =>
    convert! TrueCurve.slope_deriv (orbit_path d.val) s using 1
    · simp only [ez,width,Bsq,TrueCurve.rate,div_eq_mul_inv,inv_pow]
      ring

theorem N_deriv (i : Wall) (d : Data) (s : ℝ) :
    let q := orbit d.val s
    HasDerivAt (fun t => N i (orbit d.val t)) (-2*b i q*f i q*N i q + en i q) s := by
  intro q
  cases i with
  | frame1 =>
    convert! (((orbit_path d.val).at_i s 2).pow 2).const_mul 12 using 1
    simp [q,b,N,f,vel,ray,coord,en,el0,field]
    ring
  | frame3 =>
    convert! (derivBsq (orbit_path d.val) (sector d s).2.1).const_mul 12 using 1
    simp [q,b,N,f,vel,ray,coord,en,el0,du]
    ring
  | curvature =>
    have hp := width_pos (sector d s)
    have hw : HasDerivAt (fun t => width (orbit d.val t)) (field q 0) s :=
      ((orbit_path d.val).at_i s 0).add_const 4
    have hc := (sector d s).1.2
    unfold codazzi at hc
    convert! ((((orbit_path d.val).at_i s 4).pow 2).const_mul 12).mul
      ((hw.inv hp.ne').pow 2) using 1
    norm_num [q,b,f,N,en,el0]
    field_simp
    simp [width,field,radial,Bsq]
    linear_combination -36 * (orbit d.val s 0+4)*(orbit d.val s 5)*hc

theorem g_deriv (i : Wall) (d : Data) (s : ℝ) :
    HasDerivAt (fun t => g i (orbit d.val t)) (eg i (orbit d.val s)) s := by
  convert! ((f_deriv i d s).pow 2).add (N_deriv i d s) using 1
  simp [eg]
  ring

end Bianchi32.Scatter
