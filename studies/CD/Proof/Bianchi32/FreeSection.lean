module
public import Bianchi32.FreeDuration

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open scoped Topology

/-! Oriented linear sections. A hit on an incoming wall is measured by
the negative wall distance, so all crossings have increasing normal. -/

inductive Face where
  | incoming (i : Wall)
  | horizontal

namespace Face

def normal : Face → W → ℝ
  | .incoming i, Y => -coord i Y
  | .horizontal, Y => height Y

def level (a : Face) (d : Data) (s : ℝ) : ℝ := a.normal (walls (orbit d.val s))
def slope (a : Face) (d : Data) : ℝ := a.normal (vel (orbit d.val 0))
def speed (a : Face) (d : Data) (s : ℝ) : ℝ :=
  a.normal (vel (orbit d.val s)) + a.normal (drift (orbit d.val s))
def ideal (a : Face) (d : Data) (c : ℝ) : ℝ := (c - a.level d 0) / a.slope d
def offset (a : Face) (d : Data) (s : ℝ) : ℝ := a.level d s - a.normal (prediction d s)

variable {a : Face} {d e : Data} {L D M s t c : ℝ}

theorem normal_joint (a : Face) (Y P : W) (s : ℝ) :
    a.normal (joint Y P s) = a.normal Y + s * a.normal P := by
  cases a
  · simp only [normal,coord_joint]; ring
  · simp only [normal,height,joint]; ring

theorem normal_predict (a : Face) (d : Data) (s : ℝ) :
    a.normal (prediction d s) = a.level d 0 + s * a.slope d :=
  normal_joint _ _ _ _

theorem level_eq (a : Face) (d : Data) (s : ℝ) :
    a.level d s = a.level d 0 + s * a.slope d + a.offset d s := by
  rw [offset,normal_predict]; ring

theorem level_deriv (a : Face) (d : Data) (s : ℝ) :
    HasDerivAt (a.level d) (a.speed d s) s := by
  cases a
  · rename_i i
    convert! (wall_deriv i d s).neg using 1
    simp only [speed,normal]; ring
  · have m := wall_deriv .frame1 d s
    have u := wall_deriv .frame3 d s
    have v := wall_deriv .curvature d s
    convert! ((m.add (u.const_mul 2)).div_const 3).add (v.div_const 2) using 1
    simp only [speed,normal,height,coord]; ring

theorem level_cont (a : Face) (d : Data) : Continuous (a.level d) :=
  continuous_iff_continuousAt.mpr fun s => (level_deriv a d s).continuousAt

theorem normal_bound {A B : W} (a : Face) (h : ∀ i, |coord i A - coord i B| ≤ D) :
    |a.normal A - a.normal B| ≤ 2*D := by
  have hm := abs_le.mp (h .frame1)
  have hu := abs_le.mp (h .frame3)
  have hv := abs_le.mp (h .curvature)
  have hd := (abs_nonneg _).trans (h .frame1)
  cases a with
  | incoming i =>
    have hi := abs_le.mp (h i)
    simp only [normal,abs_le]
    constructor <;> linarith
  | horizontal =>
    simp only [coord] at hm hu hv
    simp only [normal,height,abs_le]
    constructor <;> linarith

theorem offset_bound (a : Face) (ht : t ∈ Icc 0 M) (hu : Within d L t) :
    |a.offset d t| ≤ 2*rapid L M := by
  exact normal_bound _ fun i =>
    (wall_error ht.1 hu i).trans ((error_le L ht.1).trans (rapid_mono L ht.1 ht.2))

theorem offset_pair (a : Face) (h : ErrClose d e s t D) :
    |a.offset d s - a.offset e t| ≤ 2*D := by
  have hm := abs_le.mp (h.pos .frame1)
  have hu := abs_le.mp (h.pos .frame3)
  have hv := abs_le.mp (h.pos .curvature)
  have hd := (abs_nonneg _).trans (h.pos .frame1)
  cases a with
  | incoming i =>
    have hi := abs_le.mp (h.pos i)
    simp only [offset,level,normal,abs_le]
    unfold posErr at hi
    constructor <;> linarith
  | horizontal =>
    simp only [posErr,coord] at hm hu hv
    simp only [offset,level,normal,height,abs_le]
    constructor <;> linarith

theorem speed_bound (a : Face) (ht : t ∈ Icc 0 M) (hu : Within d L t) :
    |a.speed d t - a.slope d| ≤ 2*rapid L M := by
  have hp := rapid_pos L (ht.1.trans ht.2)
  have h (i : Wall) := abs_le.mp ((speed_error ht.1 hu i).trans
    ((speed_le L ht.1).trans (rapid_mono L ht.1 ht.2)))
  cases a with
  | incoming i =>
    have hi := h i
    simp only [speed,slope,normal,abs_le]
    constructor <;> linarith
  | horizontal =>
    have hm := h .frame1
    have hu := h .frame3
    have hv := h .curvature
    simp only [coord] at hm hu hv
    simp only [speed,slope,normal,height,abs_le]
    constructor <;> linarith

end Face

end Bianchi32.Free
