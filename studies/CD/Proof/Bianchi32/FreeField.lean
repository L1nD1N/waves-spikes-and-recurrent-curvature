module
public import Bianchi32.Segments

@[expose] public section
noncomputable section
namespace Bianchi32.Free
open BianchiZero BianchiAttractor Set Filter Transport
open BianchiPast (Path Sector)
open scoped Topology

/-! Away from the walls the physical components x,z are convenient direction
variables. In these coordinates the equations close without either a division
by a signed component or a choice of angular branch. -/

def vel (q : State) : W := ray (q 0) (q 1)
def signedS (q : State) : ℝ := if 0 < q 3 then ss q else -ss q
def tiny (L : ℝ) : ℝ := Real.exp (-2*L)
def Above (L : ℝ) (Y : W) : Prop := ∀ i : Wall, L ≤ coord i Y

def drift (q : State) : W := ⟨-2*radial q, -2*radial q + 2*ee q, -2*ee q⟩
def accel (q : State) : W :=
  ⟨2*radial q*(vel q).m + 12*q 2^2 - 6*Bsq q,
   2*radial q*(vel q).u - 6*q 2^2 + 12*Bsq q - 12*radial q + 3*q 5^2,
   2*radial q*(vel q).v + 12*radial q - 12*Bsq q - 4*q 5^2⟩

variable {q : State} {L : ℝ} {d : Data}

theorem sector (d : Data) (s : ℝ) : Sector (orbit d.val s) := by
  apply (orbit_path d.val).sector
  refine ⟨(orbit_path _).stays _, orbit_pos _, ?_⟩
  rw [orbit_zero]
  exact mul_pos (weight_pos _) d.property

theorem tiny_pos (L : ℝ) : 0 < tiny L := Real.exp_pos _

theorem tiny_anti : Antitone tiny := by
  intro x y h
  exact Real.exp_le_exp.mpr (by linarith)

theorem exact_potentials (hq : Sector q) :
    q 2 ^ 2 = tiny (mm q) ∧ Bsq q = tiny (uu q) ∧ ee q = tiny (vv q) ∧
    q 5 ^ 2 = Bsq q * ee q ∧
    radial q = (1 - (vel q).m ^ 2/12 - q 2^2) * ee q := by
  obtain ⟨hs,ha,hr⟩ := hq
  refine ⟨Lane.frame.size_exp ha hr,?_,Lane.curve.size_exp ha hr,?_,?_⟩
  · rw [tiny,uu,show -2 * (-Real.log (Bsq q) / 2) = Real.log (Bsq q) by ring,
      Real.exp_log (Bsq_pos ha)]
  · rw [ee,mul_div_cancel₀ _ (Bsq_pos ha).ne']
  · rw [rho_eq ha]
    congr 1
    have H := sphere hs ha
    simp only [vel,ray,zz] at H ⊢
    linarith

theorem wall_deriv (i : Wall) (d : Data) (s : ℝ) :
    HasDerivAt (fun t => coord i (walls (orbit d.val t)))
      (coord i (vel (orbit d.val s)) + coord i (drift (orbit d.val s))) s := by
  obtain ⟨_,ha,hr⟩ := sector d s
  cases i
  · convert! derivM (orbit_path _) hr using 1; simp [dm,vel,coord,ray,drift,sub_eq_add_neg]
  · convert! derivU (orbit_path _) ha using 1
    simp only [du,vel,coord,ray,drift]; ring
  · convert! derivV (orbit_path _) ha using 1; simp [dv,vel,coord,ray,drift,sub_eq_add_neg]

theorem vel_deriv (i : Wall) (d : Data) (s : ℝ) :
    HasDerivAt (fun t => coord i (vel (orbit d.val t))) (coord i (accel (orbit d.val s))) s := by
  have x := (orbit_path d.val).at_i s 0
  have z := (orbit_path d.val).at_i s 1
  cases i
  · convert! x.add (z.const_mul 2) using 1
    simp [coord,accel,vel,ray,field,radial,Bsq]; ring
  · convert! (x.const_mul (-2)).sub z using 1
    simp [coord,accel,vel,ray,field,radial,Bsq]; ring
  · convert! (x.const_mul 2).const_add 2 using 1
    simp [coord,accel,vel,ray,field,radial,Bsq]; ring

theorem vel_bound (hq : Sector q) (i : Wall) : |coord i (vel q)| ≤ 6 := by
  have hx := abs_le.mp (BianchiPast.coord _ hq.1 0)
  have hz := abs_le.mp (BianchiPast.coord _ hq.1 1)
  cases i <;> simp only [vel,coord,ray,abs_le] <;> constructor <;> linarith

theorem small (hq : Sector q) (hl : Above L (walls q)) :
    q 2 ^ 2 ≤ tiny L ∧ Bsq q ≤ tiny L ∧ ee q ≤ tiny L ∧
    0 ≤ ee q ∧ 0 ≤ radial q ∧ radial q ≤ ee q ∧ q 5^2 ≤ tiny L := by
  obtain ⟨hm,hu,hv,_,he⟩ := exact_potentials hq
  have hm' : q 2 ^ 2 ≤ tiny L := hm.trans_le (tiny_anti (hl .frame1))
  have hu' : Bsq q ≤ tiny L := hu.trans_le (tiny_anti (hl .frame3))
  have hv' : ee q ≤ tiny L := hv.trans_le (tiny_anti (hl .curvature))
  have hv0 : 0 ≤ ee q := by rw [hv]; exact (tiny_pos _).le
  refine ⟨hm',hu',hv',hv0,by unfold radial; positivity,?_,?_⟩
  · rw [he]
    exact mul_le_of_le_one_left hv0 (by linarith [sq_nonneg (vel q).m,sq_nonneg (q 2)])
  · unfold Bsq at hu'; linarith [sq_nonneg (q 3)]

theorem drift_bound (hq : Sector q) (hl : Above L (walls q)) (i : Wall) :
    |coord i (drift q)| ≤ 2 * tiny L := by
  obtain ⟨_,_,he,_,hr,hr',_⟩ := small hq hl
  cases i <;> simp only [coord,drift,abs_le] <;> constructor <;> linarith

theorem accel_bound (hq : Sector q) (hl : Above L (walls q)) (i : Wall) :
    |coord i (accel q)| ≤ 48 * tiny L := by
  obtain ⟨hm,hu,he,_,hr,hr',ha⟩ := small hq hl
  have h := abs_le.mp (vel_bound hq i)
  have hlo := mul_le_mul_of_nonneg_left h.1 hr
  have hhi := mul_le_mul_of_nonneg_left h.2 hr
  have hb := Bsq_pos hq.2.1
  cases i <;> simp only [coord,accel,abs_le] at hlo hhi ⊢ <;> constructor <;>
    linarith [sq_nonneg (q 2),sq_nonneg (q 5)]

theorem signedS_close (hq : Sector q) (hl : Above L (walls q)) :
    |signedS q + q 0/2| ≤ tiny L := by
  have ⟨hs,ha,_⟩ := hq
  have h1 := (small hq hl).2.2.1
  have h2 := hsq ha
  have h3 := (small hq hl).2.2.2.1
  have h4 := mixed hs ha
  have hab : |ss q| ≤ 1 := by
    have hb : ss q^2 ≤ 1^2 := by
      linarith [sphere hs ha, sq_nonneg (zz q), sq_nonneg (q 2), Bsq_pos ha]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hb (by norm_num))
  have hhh := abs_le_of_sq_le_sq' (show hh q ^ 2 ≤ 1 ^ 2 by linarith) (by norm_num)
  rw [signedS]
  split
  next h =>
    have hp : 0 ≤ hh q := div_nonneg h.le (amp_pos ha).le
    have hh1 : 1-hh q ≤ tiny L := by
      nlinarith only [h1,h2,mul_nonneg hp (sub_nonneg.mpr hhh.2)]
    rw [show ss q + q 0/2 = ss q * (1-hh q) by linarith,abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hhh.2)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hhh.2) hab).trans hh1
  next h =>
    have hp : hh q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (amp_pos ha).le
    have hh1 : 1+hh q ≤ tiny L := by
      nlinarith only [h1,h2,mul_nonpos_of_nonpos_of_nonneg hp (by linarith : 0 ≤ 1+hh q)]
    have hh2 : 0 ≤ 1+hh q := by linarith
    rw [show -ss q + q 0/2 = -(ss q * (1+hh q)) by linarith,abs_neg,abs_mul,
      abs_of_nonneg hh2]
    exact (mul_le_of_le_one_left hh2 hab).trans hh1

end Bianchi32.Free
