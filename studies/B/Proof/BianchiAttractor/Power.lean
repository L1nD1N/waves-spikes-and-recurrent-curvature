module
public import BianchiAttractor.Ratios

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

/-! The last ratio is replaced by a positive integral power of a new
coordinate. The field extends smoothly through s=0. Surjectivity onto
both signs will use an odd exponent. -/

def spread (m : ℕ) (y : Vec) : Vec := ![y 0,y 1,y 2,y 3^(m+1)]
def amp (m : ℕ) (y : Vec) := weight (spread m y)
def point (m : ℕ) (y : Vec) := stateOf (spread m y)

def drift (m : ℕ) (y : Vec) : Vec :=
  ![2*y 0,2*y 1,0,2*y 3/((m:ℝ)+1)]
def bend (m : ℕ) (y : Vec) : Vec :=
  ![-(y 0)^2+6*(y 3^(m+1))^2-4*(y 2)^2-3, 2*lead y*y 1-4*y 2,
    (-2*lead y-y 0)*y 2+3*y 1, (-lead y-3*y 0)*y 3/((m:ℝ)+1)]
def lifted (m : ℕ) (y : Vec) : Vec := drift m y + amp m y • bend m y

variable (m : ℕ) (y : Vec)

lemma point_mem : point m y ∈ space := (stateOf_space _).1
lemma point_pos : 0 < point m y 5 := (stateOf_space _).2
lemma point_eq : point m y =
    ![amp m y*lead y,amp m y*y 0,amp m y*y 3^(m+1),
      amp m y*y 1,amp m y*y 2,amp m y] := rfl

lemma spread_smooth : ContDiff ℝ ⊤ (spread m) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [spread] <;> fun_prop

lemma amp_smooth : ContDiff ℝ ⊤ (amp m) := weight_smooth.comp (spread_smooth m)

lemma lifted_smooth : ContDiff ℝ 1 (lifted m) := by
  have hd : ContDiff ℝ 1 (drift m) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [drift] <;> fun_prop
  have hp : ContDiff ℝ 1 (bend m) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [bend,lead] <;> fun_prop
  exact hd.add (((amp_smooth m).of_le (by simp : (1:WithTop ℕ∞) ≤ ⊤)).smul hp)

def line (y v : Vec) (t : ℝ) : Vec := y+t • v

@[simp] lemma line_zero (y v : Vec) : line y v 0 = y := by simp [line]

lemma line_deriv (y v : Vec) : HasDerivAt (line y v) v 0 := by
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y

lemma along (f : Vec → ℝ) (hf : Differentiable ℝ f) (y v : Vec) :
    HasDerivAt (fun t => f (line y v t)) (fderiv ℝ f y v) 0 :=
  (hf y).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_deriv y v) (line_zero y v).symm

lemma power_deriv (v : Vec) :
    HasDerivAt (fun t => (line y v t 3)^(m+1))
      (((m:ℝ)+1)*y 3^m*v 3) 0 := by
  simpa only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,line_zero] using!
    (hasDerivAt_pi.mp (line_deriv y v) 3).pow (m+1)

lemma bend_power :
    HasDerivAt (fun t => (line y (bend m y) t 3)^(m+1))
      ((-lead y-3*y 0)*y 3^(m+1)) 0 := by
  convert! power_deriv m y (bend m y) using 1
  simp [bend,pow_succ]
  field_simp

lemma bend_mass :
    HasDerivAt (fun t => mass (spread m (line y (bend m y) t)))
      (-2*y 0*mass (spread m y)) 0 := by
  have h := hasDerivAt_pi.mp (line_deriv y (bend m y))
  have hl := ((h 1).const_mul (-2)).mul (h 2)
  have he := ((((hl.pow 2).add (hl.mul (h 0))).add ((h 0).pow 2)).div_const 3)
  convert! ((((he.const_add 1).add ((h 1).pow 2)).add ((h 2).pow 2)).add
    ((bend_power m y).pow 2)) using 1
  simp [mass,lead,spread,bend]
  ring

theorem bend_amp :
    fderiv ℝ (amp m) y (bend m y) = amp m y*y 0 := by
  have hp := mass_pos (spread m y)
  have hs := Real.sqrt_pos.mpr hp
  have hh := along (amp m) ((amp_smooth m).differentiable (by simp)) y (bend m y)
  apply hh.unique
  have hd := (bend_mass m y).sqrt (by simpa using hp.ne')
  convert! hd.inv (by simpa using hs.ne') using 1
  simp only [amp,weight,line_zero]
  field_simp
  nlinarith only [congrArg (fun z => z * y 0) (Real.sq_sqrt hp.le)]

end BianchiAttractor

