module
public import Bianchi32.FlightBase

@[expose] public section
noncomputable section
namespace Bianchi32.Flight
open BianchiZero BianchiPast BianchiAttractor Filter Chamber Set Lane
open scoped Topology

theorem a_strict (d : Data) (t : ℝ) : 0 < orbit d.val t 5 :=
  a_pos (orbit_path _) (orbit_pos _) t

def rate : Wall → State → ℝ
  | .frame1 => dm
  | .frame3 => du
  | .curvature => dv

theorem wall_deriv (d : Data) (i : Wall) (t : ℝ) :
    HasDerivAt (fun s => coord i (walls (orbit d.val s))) (rate i (orbit d.val t)) t := by
  cases i
  · exact derivM (orbit_path _) (r_pos d t)
  · exact derivU (orbit_path _) (a_strict d t)
  · exact derivV (orbit_path _) (a_strict d t)

theorem rate_bound (i : Wall) {q : State} (hs : q ∈ space) (ha : 0 < q 5) :
    |rate i q| ≤ 12 := by
  have hx := abs_le.mp (BianchiPast.coord q hs 0)
  have hz := abs_le.mp (BianchiPast.coord q hs 1)
  have hρ : 0 ≤ radial q := by unfold radial; positivity
  have hρ' : radial q ≤ 1 := by
    have hg := hs.1
    unfold gauss at hg
    unfold radial
    nlinarith only [hg,sq_nonneg (q 0+q 1),sq_nonneg (q 0),sq_nonneg (q 1),
      sq_nonneg (q 2),sq_nonneg (q 3)]
  have he : 0 ≤ ee q := div_nonneg (sq_nonneg _) (Bsq_pos ha).le
  have he' : ee q ≤ 1 := by linarith [hsq ha,sq_nonneg (hh q)]
  cases i <;> simp only [rate,dm,du,dv,abs_le] <;> constructor <;> linarith

theorem wall_change (d : Data) (i : Wall) (t : ℝ) :
    |coord i (walls (orbit d.val t)) - coord i (walls (orbit d.val 0))| ≤ 12 * |t| := by
  have h := (convex_univ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => coord i (walls (orbit d.val s))) (f' := fun s => rate i (orbit d.val s))
    (C := 12) (fun s _ => (wall_deriv d i s).hasDerivWithinAt)
    (fun s _ => by rw [Real.norm_eq_abs]; exact rate_bound i ((orbit_path _).stays _) (a_strict d s))
    (mem_univ (0 : ℝ)) (mem_univ t)
  simpa only [Real.norm_eq_abs, sub_zero] using h

end Bianchi32.Flight
