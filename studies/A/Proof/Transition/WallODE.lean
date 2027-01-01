module
public import Transition.WallBasic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! A pointwise statement of the background and linear equations.
All differentiation is with respect to the same time variable. In the
canonical coordinates ρ = w′ − (1 − mT)w, the last component satisfies
ρ′ = −(1 − mT)ρ − z²w − 2mSz p. -/

structure ProfileAt (m : ℝ) (T S z : ℝ → ℝ) (t : ℝ) : Prop where
  dT : HasDerivAt T (m*(S t)^2) t
  dS : HasDerivAt S (-m*S t*T t) t
  dz : HasDerivAt z (-z t) t
  unit : (S t)^2 + (T t)^2 = 1
  freq : z t ≠ 0

def seedRHS (m z : ℝ) (x : Quad) : Quad :=
  ![x 1, -z^2*x 0, x 3, (m^2-z^2)*x 2]

def rawRHS (m T S z : ℝ) (y : Quad) : Quad :=
  ![y 1, -(z^2+2*m^2*S^2)*y 0 - 2*m*S*y 2,
    -m*T*y 2 + z^2*y 3, m*T*y 3 - y 2 - 2*m*S*y 0]

def wallRHS (m T S z : ℝ) (y : Quad) : Quad :=
  ![y 1, -(z^2+2*m^2*S^2)*y 0 - 2*m*S*z*y 2,
    (1-m*T)*y 2 + y 3, -(1-m*T)*y 3 - z^2*y 2 - 2*m*S*z*y 0]

def SeedAt (m : ℝ) (z : ℝ → ℝ) (x : ℝ → Quad) (t : ℝ) : Prop :=
  HasDerivAt x (seedRHS m (z t) (x t)) t

def RawAt (m : ℝ) (T S z : ℝ → ℝ) (y : ℝ → Quad) (t : ℝ) : Prop :=
  HasDerivAt y (rawRHS m (T t) (S t) (z t) (y t)) t

def WallAt (m : ℝ) (T S z : ℝ → ℝ) (y : ℝ → Quad) (t : ℝ) : Prop :=
  HasDerivAt y (wallRHS m (T t) (S t) (z t) (y t)) t

variable {m t : ℝ} {S T z : ℝ → ℝ} {x y : ℝ → Quad}

theorem quad_deriv {v : Quad} :
    HasDerivAt x v t ↔
      HasDerivAt (fun s => x s 0) (v 0) t ∧
      HasDerivAt (fun s => x s 1) (v 1) t ∧
      HasDerivAt (fun s => x s 2) (v 2) t ∧
      HasDerivAt (fun s => x s 3) (v 3) t := by
  rw [hasDerivAt_pi]
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨h₀,h₁,h₂,h₃⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃

theorem seed_components :
    SeedAt m z x t ↔
      HasDerivAt (fun s => x s 0) (x t 1) t ∧
      HasDerivAt (fun s => x s 1) (-(z t)^2*x t 0) t ∧
      HasDerivAt (fun s => x s 2) (x t 3) t ∧
      HasDerivAt (fun s => x s 3) ((m^2-(z t)^2)*x t 2) t := quad_deriv

theorem raw_components :
    RawAt m T S z y t ↔
      HasDerivAt (fun s => y s 0) (y t 1) t ∧
      HasDerivAt (fun s => y s 1)
        (-((z t)^2+2*m^2*(S t)^2)*y t 0 - 2*m*S t*y t 2) t ∧
      HasDerivAt (fun s => y s 2) (-m*T t*y t 2 + (z t)^2*y t 3) t ∧
      HasDerivAt (fun s => y s 3) (m*T t*y t 3 - y t 2 - 2*m*S t*y t 0) t :=
  quad_deriv

theorem wall_components :
    WallAt m T S z y t ↔
      HasDerivAt (fun s => y s 0) (y t 1) t ∧
      HasDerivAt (fun s => y s 1)
        (-((z t)^2+2*m^2*(S t)^2)*y t 0 - 2*m*S t*z t*y t 2) t ∧
      HasDerivAt (fun s => y s 2) ((1-m*T t)*y t 2 + y t 3) t ∧
      HasDerivAt (fun s => y s 3)
        (-(1-m*T t)*y t 3 - (z t)^2*y t 2 - 2*m*S t*z t*y t 0) t :=
  quad_deriv

theorem seed_of_deriv {U U' V V' : ℝ → ℝ}
    (hu : HasDerivAt U (U' t) t) (hu' : HasDerivAt U' (-(z t)^2*U t) t)
    (hv : HasDerivAt V (V' t) t) (hv' : HasDerivAt V' ((m^2-(z t)^2)*V t) t) :
    SeedAt m z (fun s => ![U s,U' s,V s,V' s]) t :=
  seed_components.mpr ⟨hu,hu',hv,hv'⟩

theorem SeedAt.rotate (h : ProfileAt m T S z t) (hx : SeedAt m z x t) :
    RawAt m T S z (fun s => Wall.rotate m (T s) (S s) (x s)) t := by
  obtain ⟨hu,hu',hv,hv'⟩ := seed_components.mp hx
  have hb := (h.dS.neg.mul hu).add (h.dT.mul hv)
  have hn := ((h.dS.mul hu').add (hv.const_mul m)).sub (h.dT.mul hv')
  have hp := (h.dT.neg.mul hu).sub (h.dS.mul hv)
  have hq := ((h.dT.neg.mul hu').sub (h.dS.mul hv')).add
    ((h.dS.const_mul m).mul hb)
  rw [raw_components]
  refine ⟨?_,?_,?_,?_⟩
  · convert! hp using 1
    simp [Wall.rotate,beta,numerator]
    ring
  · convert! hq using 1
    simp [Wall.rotate,beta,numerator]
    linear_combination m^2*S t*x t 2 * h.unit
  · convert! hn using 1
    simp [Wall.rotate,beta,numerator]
    linear_combination m*x t 3 * h.unit
  · convert! hb using 1
    simp [Wall.rotate,beta,numerator]
    linear_combination m*x t 2 * h.unit

theorem RawAt.dilate (h : ProfileAt m T S z t) (hy : RawAt m T S z y t) :
    WallAt m T S z (fun s => Wall.dilate (z s) (y s)) t := by
  obtain ⟨hp,hq,hn,hb⟩ := raw_components.mp hy
  have hz := h.freq
  rw [wall_components]
  refine ⟨hp,?_,?_,?_⟩
  · convert! hq using 1
    simp [Wall.dilate]
    field_simp
  · convert! hn.div h.dz hz using 1
    simp [Wall.dilate]
    field_simp
    ring
  · convert! h.dz.mul hb using 1
    simp [Wall.dilate]
    field_simp
    ring

theorem WallAt.undilate (h : ProfileAt m T S z t) (hy : WallAt m T S z y t) :
    RawAt m T S z (fun s => Wall.undilate (z s) (y s)) t := by
  obtain ⟨hp,hq,hw,hr⟩ := wall_components.mp hy
  have hz := h.freq
  rw [raw_components]
  refine ⟨hp,?_,?_,?_⟩
  · convert! hq using 1
    simp [Wall.undilate]
    ring
  · convert! h.dz.mul hw using 1
    simp [Wall.undilate]
    field_simp
    ring
  · convert! hr.div h.dz hz using 1
    simp [Wall.undilate]
    field_simp
    ring

theorem RawAt.unrotate (h : ProfileAt m T S z t) (hy : RawAt m T S z y t) :
    SeedAt m z (fun s => Wall.unrotate m (T s) (S s) (y s)) t := by
  obtain ⟨hp,hq,hn,hb⟩ := raw_components.mp hy
  have hu := (h.dT.neg.mul hp).sub (h.dS.mul hb)
  have hu' := ((h.dT.neg.mul hq).add (h.dS.mul hn)).add
    (((h.dS.pow 2).const_mul m).mul hp)
  have hv := (h.dS.neg.mul hp).add (h.dT.mul hb)
  have hv' := (((h.dS.neg.mul hq).sub (h.dT.mul hn)).add (hb.const_mul m)).sub
    (((h.dS.const_mul m).mul h.dT).mul hp)
  rw [seed_components]
  refine ⟨?_,?_,?_,?_⟩
  · convert! hu using 1
    simp [Wall.unrotate]
    ring
  · convert! hu' using 1
    simp [Wall.unrotate]
    ring
  · convert! hv using 1
    simp [Wall.unrotate]
    linear_combination -m*y t 3 * h.unit
  · convert! hv' using 1
    simp [Wall.unrotate]
    linear_combination -(m^2*S t*y t 0 + m*y t 2) * h.unit

/-- The transformation (2) intertwines the seed and wall equations. -/
theorem toWall_deriv (h : ProfileAt m T S z t) (hx : SeedAt m z x t) :
    WallAt m T S z (fun s => toWall m (T s) (S s) (z s) (x s)) t :=
  RawAt.dilate h (SeedAt.rotate h hx)

/-- The reverse implication holds pointwise on any smooth wall profile. -/
theorem fromWall_deriv (h : ProfileAt m T S z t) (hy : WallAt m T S z y t) :
    SeedAt m z (fun s => fromWall m (T s) (S s) (z s) (y s)) t :=
  RawAt.unrotate h (WallAt.undilate h hy)

/-- Four scalar first derivatives suffice, with U′ and V′ represented as
functions. The result is a genuine derivative of the transformed curve. -/
theorem transform {U U' V V' : ℝ → ℝ} (h : ProfileAt m T S z t)
    (hu : HasDerivAt U (U' t) t) (hu' : HasDerivAt U' (-(z t)^2*U t) t)
    (hv : HasDerivAt V (V' t) t) (hv' : HasDerivAt V' ((m^2-(z t)^2)*V t) t) :
    let y := fun s => toWall m (T s) (S s) (z s) ![U s,U' s,V s,V' s]
    HasDerivAt y (wallRHS m (T t) (S t) (z t) (y t)) t :=
  toWall_deriv h (seed_of_deriv hu hu' hv hv')

/-- Removing the time-dependent momentum shear recovers the symmetric
second-order system. The first pair gives the p-equation directly. -/
theorem symmetric (h : ProfileAt m T S z t) (hy : WallAt m T S z y t) :
    HasDerivAt (fun s => y s 1)
      (-((z t)^2+2*m^2*(S t)^2)*y t 0 - 2*m*S t*z t*y t 2) t ∧
    HasDerivAt (fun s => (1-m*T s)*y s 2 + y s 3)
      (-((z t)^2+m^2*(S t)^2-(1-m*T t)^2)*y t 2 - 2*m*S t*z t*y t 0) t := by
  obtain ⟨_,hq,hw,hr⟩ := wall_components.mp hy
  refine ⟨hq,?_⟩
  convert! (((h.dT.const_mul m).const_sub 1).mul hw).add hr using 1
  ring

end Transition.Wall
