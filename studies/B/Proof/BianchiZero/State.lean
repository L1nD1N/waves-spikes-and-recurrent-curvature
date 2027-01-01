module
public import BianchiZero.Continuation
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! # Signed vacuum system
Indices 0,1,2,3,4,5 are Σ₁, Σ₃, R₁, R₃, N₋, A.
In the field we use 1 - Σ² = N₋² + A² to extend the vector field off the
constraint surface polynomially. All physical statements are on the surface.
-/
noncomputable section
namespace BianchiZero
open Set Filter Metric Continuation
open scoped Topology

abbrev State := Fin 6 → ℝ
def radial (q : State) : ℝ := q 4 ^ 2 + q 5 ^ 2
def gauss (q : State) : ℝ :=
  q 0^2+q 0*q 1+q 1^2+3*(q 2^2+q 3^2+q 4^2+q 5^2)-3
def codazzi (q : State) : ℝ := 2*q 3*q 4+q 0*q 5
def space : Set State := {q | gauss q = 0 ∧ codazzi q = 0}

def field (q : State) : State :=
  ![2*radial q*q 0-6*q 3^2+8*q 4^2,
    2*radial q*q 1+6*q 2^2-4*q 4^2-3*q 5^2,
    (2*radial q-q 0-2*q 1)*q 2,
    (2*radial q+2*q 0+q 1)*q 3-4*q 4*q 5,
    -2*(1-radial q+q 0)*q 4+3*q 3*q 5,
    (-2+2*radial q+q 1)*q 5]

def IsOrbit (f : ℝ → State) : Prop := ∀ t, HasDerivAt f (field (f t)) t

def normalizedK (q : State) : ℝ :=
  curv (q 0) (q 1) (q 3^2) (q 4^2) (q 5^2)

def Classified (q : State) : Prop :=
  Listed (q 0) (q 1) (q 3^2) (q 4^2) (q 5^2)

lemma field_smooth : ContDiff ℝ 1 field := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [field,radial] <;> fun_prop

lemma normalizedK_continuous : Continuous normalizedK := by
  unfold normalizedK curv
  fun_prop

lemma energy_eq {q : State} (h : q ∈ space) :
    energy (q 0) (q 1) (q 3^2) (q 4^2) (q 5^2) = q 2^2 := by
  have H := h.1
  unfold gauss at H
  unfold energy
  linear_combination -H/3

lemma space_compact : IsCompact space := by
  have hclosed : IsClosed space := by
    unfold space gauss codazzi
    rw [Set.ofPred_and]
    apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
  refine (isCompact_closedBall (0 : State) 2).of_isClosed_subset hclosed ?_
  intro q hq
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  have he := hq.1
  unfold gauss at he
  have hxz := sq_nonneg (q 0 + 2*q 1)
  have hzx := sq_nonneg (q 1 + 2*q 0)
  have hr := sq_nonneg (q 2)
  have hb := sq_nonneg (q 3)
  have hn := sq_nonneg (q 4)
  have ha := sq_nonneg (q 5)
  intro i
  rw [Real.norm_eq_abs]
  have h : q i ^ 2 ≤ 2^2 := by fin_cases i <;> norm_num <;> nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' h (by norm_num))

variable {f : ℝ → State} {t : ℝ}

lemma codazzi_deriv (h : HasDerivAt f (field (f t)) t) :
    HasDerivAt (fun y => codazzi (f y))
      ((4*radial (f t)+f t 1-2)*codazzi (f t)) t := by
  have h' := hasDerivAt_pi.mp h
  have H := (((h' 3).const_mul 2).mul (h' 4)).add ((h' 0).mul (h' 5))
  convert H using 1
  · funext y; simp [codazzi]
  · simp [field, codazzi, radial]; ring

lemma gauss_deriv (h : HasDerivAt f (field (f t)) t) :
    HasDerivAt (fun y => gauss (f y))
      (4*radial (f t)*gauss (f t) - 3*f t 5*codazzi (f t)) t := by
  have h' := hasDerivAt_pi.mp h
  have A := (((h' 0).pow 2).add ((h' 0).mul (h' 1))).add ((h' 1).pow 2)
  have B := ((((h' 2).pow 2).add ((h' 3).pow 2)).add ((h' 4).pow 2)).add ((h' 5).pow 2)
  have H := (A.add (B.const_mul 3)).sub_const 3
  convert H using 1
  · funext y; simp [gauss]
  · simp [field, codazzi, gauss, radial]; ring

theorem trapped_space : Trapped field space := by
  intro S f ho hc h0 hq hf
  have c (t : ℝ) (ht : t ∈ S) := (hf t ht).continuousAt
  have ce (t : ℝ) (ht : t ∈ S) (i : Fin 6) : ContinuousAt (fun u => f u i) t :=
    (continuous_apply i).continuousAt.comp (c t ht)
  have cr (t : ℝ) (ht : t ∈ S) : ContinuousAt (fun u => 4*radial (f u)) t :=
    continuousAt_const.mul (((ce t ht 4).pow 2).add ((ce t ht 5).pow 2))
  have c1 : ∀ t ∈ S, codazzi (f t) = 0 := by
    refine scalar_zero ho hc (f := fun t => codazzi (f t))
      (b := fun t => 4*radial (f t)+f t 1-2) ?_ (fun t ht => codazzi_deriv (hf t ht)) h0 hq.2
    intro t ht
    exact ((cr t ht).add (ce t ht 1)).sub continuousAt_const
  have c2 : ∀ t ∈ S, gauss (f t) = 0 := by
    refine scalar_zero ho hc (f := fun t => gauss (f t))
      (b := fun t => 4*radial (f t)) ?_ ?_ h0 hq.1
    · exact cr
    · intro t ht
      simpa only [c1 t ht,mul_zero,sub_zero] using gauss_deriv (hf t ht)
  exact fun t ht => ⟨c2 t ht,c1 t ht⟩

lemma IsOrbit.stays (h : IsOrbit f) (h0 : f 0 ∈ space) (t : ℝ) : f t ∈ space :=
  trapped_space univ f isOpen_univ isPreconnected_univ trivial h0 (fun s _ => h s) t trivial

lemma IsOrbit.unique {g : ℝ → State} (hf : IsOrbit f) (hg : IsOrbit g)
    (he : f t = g t) : f = g := by
  have h := agree field_smooth isOpen_univ isPreconnected_univ (fun s _ => hf s)
    (fun s _ => hg s) (mem_univ t) he
  exact funext fun s => h (mem_univ s)

theorem orbit_exists_unique {q : State} (hq : q ∈ space) :
    ∃! f : ℝ → State, f 0 = q ∧ IsOrbit f := by
  obtain ⟨f,h0,hf⟩ := global_solution field_smooth space_compact trapped_space hq
  exact ⟨f,⟨h0,hf⟩,fun g hg => IsOrbit.unique hg.2 hf (hg.1.trans h0.symm)⟩

end BianchiZero
