module
public import BianchiAttractor.Determinant
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter MeasureTheory
open scoped Topology


/-- Four global dimensionless ratios in order z/a, b/a, n/a, r/a.
These span all real quadruples, including zero and negative last entries. -/
def ratios (q : State) : Vec :=
  ![q 1/q 5, q 3/q 5, q 4/q 5, q 2/q 5]

def lead (y : Vec) := -2*y 1*y 2
def mass (y : Vec) :=
  1 + (lead y ^ 2 + lead y*y 0 + y 0^2)/3 + y 1^2+y 2^2+y 3^2
def weight (y : Vec) := (Real.sqrt (mass y))⁻¹
def recover (y : Vec) (a : ℝ) : State :=
  ![a*lead y,a*y 0,a*y 3,a*y 1,a*y 2,a]

def stateOf (y : Vec) := recover y (weight y)

lemma mass_pos (y : Vec) : 0 < mass y := by
  unfold mass
  nlinarith [sq_nonneg (lead y+y 0),sq_nonneg (lead y),sq_nonneg (y 0),
    sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]

lemma weight_pos (y : Vec) : 0 < weight y := inv_pos.mpr (Real.sqrt_pos.mpr (mass_pos y))

lemma weight_eq (y : Vec) : (weight y)^2 * mass y = 1 := by
  rw [weight,inv_pow,Real.sq_sqrt (mass_pos y).le,inv_mul_cancel₀ (mass_pos y).ne']

lemma recover_gauss (y : Vec) (a : ℝ) :
    gauss (recover y a) = 3*(a^2*mass y-1) := by
  simp [gauss,mass,recover]
  ring

theorem stateOf_space (y : Vec) : stateOf y ∈ space ∧ 0 < stateOf y 5 := by
  refine ⟨⟨?_,?_⟩,weight_pos y⟩
  · rw [stateOf,recover_gauss,weight_eq]
    norm_num
  · simp [codazzi,stateOf,recover,lead]
    ring

theorem ratios_stateOf (y : Vec) : ratios (stateOf y) = y := by
  ext i
  fin_cases i <;> simp [ratios,stateOf,recover,(weight_pos y).ne']

theorem stateOf_ratios {q : State} (hq : q ∈ space) (ha : 0 < q 5) :
    stateOf (ratios q) = q := by
  have he : recover (ratios q) (q 5) = q := by
    ext i
    fin_cases i <;> simp [recover,ratios,lead] <;> field_simp
    have hh := hq.2
    unfold codazzi at hh
    linarith
  have hg := recover_gauss (ratios q) (q 5)
  rw [he,hq.1] at hg
  have hu : weight (ratios q) = q 5 := by
    apply (sq_eq_sq₀ (weight_pos _).le ha.le).mp
    apply mul_right_cancel₀ (mass_pos (ratios q)).ne'
    linarith [weight_eq (ratios q)]
  rw [stateOf,hu,he]

theorem weight_smooth : ContDiff ℝ ⊤ weight := by
  have hh : ContDiff ℝ ⊤ lead := by unfold lead; fun_prop
  have hm : ContDiff ℝ ⊤ mass := by unfold mass; fun_prop
  have hw : ContDiff ℝ ⊤ weight := by
    unfold weight
    exact (hm.sqrt (fun y => (mass_pos y).ne')).inv
      (fun y => (Real.sqrt_pos.mpr (mass_pos y)).ne')
  exact hw

theorem stateOf_smooth : ContDiff ℝ ⊤ stateOf := by
  have hh : ContDiff ℝ ⊤ lead := by unfold lead; fun_prop
  have hw := weight_smooth
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [stateOf,recover] <;> fun_prop

theorem ratios_smooth : ContDiffOn ℝ ⊤ ratios {q | 0 < q 5} := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [ratios] <;> fun_prop (disch := exact (show 0 < q 5 from hq).ne')

end BianchiAttractor
