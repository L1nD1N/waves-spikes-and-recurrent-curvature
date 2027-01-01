module
public import BianchiPast.Path

@[expose] public section

/-! # Transverse coordinates, valid also at the Taub endpoint -/
noncomputable section
namespace BianchiPast
open BianchiZero Set Filter Metric
open scoped Topology NNReal


def D (q : State) : ℝ := 2-q 1-q 5
def P (q : State) : ℝ := q 0 + q 1/2 - 3*q 5/2
def M (q : State) : ℝ := q 3 - q 4
def L (q : State) : ℝ := q 3 + q 4
def E (q : State) : ℝ := 2*radial q - q 5
def K (q : State) : ℝ := 2*radial q - q 0 - 2*q 1
def V (q : State) : ℝ := q 1 - q 0 + 3*q 5
def dV (q : State) : ℝ := field q 1 - field q 0 + 3*field q 5
def dD (q : State) : ℝ := (2*radial q + q 5)*D q - 6*q 2^2
def dP (q : State) : ℝ :=
  2*radial q*P q - 6*L q*M q + 3/2*q 5*D q + 3*q 2^2
def dM (q : State) : ℝ := (2*radial q - D q/2)*M q + (2*P q + D q/2)*L q
def dL (q : State) : ℝ := (E q-D q/2)*L q + (D q/2+7*q 5+2*P q)*M q
def dA (q : State) : ℝ := (E q-D q)*q 5

@[fun_prop] lemma cd : Continuous D := by unfold D; fun_prop
@[fun_prop] lemma cp : Continuous P := by unfold P; fun_prop
@[fun_prop] lemma cm : Continuous M := by unfold M; fun_prop
@[fun_prop] lemma cl : Continuous L := by unfold L; fun_prop
@[fun_prop] lemma ce : Continuous E := by unfold E radial; fun_prop
@[fun_prop] lemma ck : Continuous K := by unfold K radial; fun_prop
@[fun_prop] lemma cv : Continuous V := by unfold V; fun_prop
@[fun_prop] lemma cfield : Continuous field := field_smooth.continuous
@[fun_prop] lemma cdv : Continuous dV := by unfold dV; fun_prop

variable {q : State} {f : ℝ → State}

lemma defect (h : q ∈ space) :
    D q = (D q)^2/4 + (P q)^2/3 + (M q)^2 + (q 2)^2 := by
  obtain ⟨hg,hj⟩ := h
  unfold gauss at hg
  unfold codazzi at hj
  unfold P D M
  linear_combination hj - hg/3

lemma Dpos (h : q ∈ space) : 0 ≤ D q := by
  rw [defect h]
  positivity

lemma reducedE (h : q ∈ space) :
    E q = -q 5*P q - q 5*D q/2 - L q*M q + M q^2 := by
  have hj := h.2
  unfold codazzi at hj
  unfold E radial L M P D
  linear_combination hj

lemma circle (h : q ∈ space) :
    L q ^ 2 - M q ^ 2 + 2*q 0*q 5 = 0 := by
  have hj := h.2
  unfold codazzi at hj
  unfold L M
  linear_combination 2*hj

lemma t3_sign (h : q 0 = -1) (hz : q 1 = 2) (hn : q 4 = 0) (ha : q 5 = 0) :
    K q = -3 := by norm_num [K,radial,h,hz,hn,ha]

lemma dD_id (q : State) : -field q 1 - field q 5 = dD q := by
  simp [dD,D,field,radial]; ring

lemma dP_id (q : State) :
    field q 0 + field q 1/2 - 3*field q 5/2 = dP q := by
  simp [dP,P,D,L,M,field,radial]; ring

lemma dM_id (q : State) : field q 3 - field q 4 = dM q := by
  simp [dM,M,L,P,D,field,radial]; ring

lemma dL_id (q : State) : field q 3 + field q 4 = dL q := by
  simp [dL,E,L,P,M,D,field,radial]; ring

lemma dA_id (q : State) : field q 5 = dA q := by
  simp [dA,E,D,field]; left; ring

lemma K_id (q : State) : field q 2 = K q*q 2 := by simp [K,field]

variable (h : Path f) (t : ℝ)
include h
lemma Path.D' : HasDerivAt (fun s => D (f s)) (dD (f t)) t := by
  rw [← dD_id]; exact ((h.at_i t 1).const_sub 2).sub (h.at_i t 5)
lemma Path.P' : HasDerivAt (fun s => P (f s)) (dP (f t)) t := by
  rw [← dP_id]
  exact ((h.at_i t 0).add ((h.at_i t 1).div_const 2)).sub
    (((h.at_i t 5).const_mul 3).div_const 2)
lemma Path.M' : HasDerivAt (fun s => M (f s)) (dM (f t)) t := by
  rw [← dM_id]; exact (h.at_i t 3).sub (h.at_i t 4)
lemma Path.L' : HasDerivAt (fun s => L (f s)) (dL (f t)) t := by
  rw [← dL_id]; exact (h.at_i t 3).add (h.at_i t 4)
lemma Path.A' : HasDerivAt (fun s => f s 5) (dA (f t)) t := by
  rw [← dA_id]; exact h.at_i t 5
lemma Path.R' : HasDerivAt (fun s => f s 2) (K (f t)*f t 2) t := by
  rw [← K_id]; exact h.at_i t 2
lemma Path.V' : HasDerivAt (fun s => V (f s)) (dV (f t)) t :=
  ((h.at_i t 1).sub (h.at_i t 0)).add ((h.at_i t 5).const_mul 3)

end BianchiPast
