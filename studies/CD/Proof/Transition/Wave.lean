module
public import Transition.Readout
public import Transition.TiltMode
public import Transition.WallProfile
public import Transition.Crest
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
noncomputable section
namespace Transition.Wave
open Tilt Wall Complex Readout

def bg (m T S : ℝ) : Base ℂ := ⟨![-m*T,0,0,m*S],1,0,0⟩
def embed (m S z : ℝ) (y : Quad) : Vec ℂ :=
  ![y 1, -I * y 3, I * z * y 0, (z*y 2+m*S*y 0 : ℝ)]
def liftWall (m T S z : ℝ) (x : Quad) : Mode ℂ :=
  (embed m S z (toWall m T S z x), -m*x 0/2, 0)
def gen (m T S z : ℝ) (v : Vec ℂ) :=
  (I*z) • J v + Fu (bg m T S).U 0 v

theorem rhs_of_bg (m T S z : ℝ) (v : Mode ℂ) :
    ((bg m T S).rhs (I*z) v).1 = gen m T S z v.1 := by
  simp [bg, Base.rhs, Base.forcing, Base.e, unmix, mix, gen]

theorem momentum (m T S z : ℝ) (x : Quad) (hu : S^2+T^2=1) :
    (bg m T S).lin (I*z) (liftWall m T S z x) = 0 := by
  have H : (S : ℂ)^2+(T : ℂ)^2=1 := by exact_mod_cast hu
  simp [bg, liftWall, embed, Base.lin, Base.coeff, Base.e, mix, dot, J, toWall_eq, beta]
  linear_combination (I*z*m*x 0/2) * H

theorem mu_deriv (m T S z : ℝ) (x : Quad) (hz : z ≠ 0) (hu : S^2+T^2=1) :
    ((bg m T S).rhs (I*z) (liftWall m T S z x)).2.1 = -m*x 1/2 := by
  have H : (S : ℂ)^2+(T : ℂ)^2=1 := by exact_mod_cast hu
  simp [Base.rhs, bg, liftWall, embed, dot, toWall_eq, beta, numerator, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hz)]
  linear_combination -(m*x 1-m^2*S*x 2) * H

variable {m t : ℝ} {S T z : ℝ → ℝ} {x y : ℝ → Quad}

/-- The lapse speed is absorbed into z. The phase convention is
Re(f exp(i κ θ)) for the physical field. -/
theorem embed_deriv (h : ProfileAt m T S z t) (hy : WallAt m T S z y t) :
    HasDerivAt (fun s => embed m (S s) (z s) (y s))
      (gen m (T t) (S t) (z t) (embed m (S t) (z t) (y t))) t := by
  obtain ⟨hp,hq,hw,hr⟩ := wall_components.mp hy
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · convert! hq.ofReal_comp using 1
    simp [gen, bg, J, Fu, embed]
    ring_nf
    simp [I_sq]
    ring
  · convert! hr.ofReal_comp.const_mul (-I) using 1
    simp [gen, bg, J, Fu, embed]
    ring
  · convert! (h.dz.ofReal_comp.const_mul I).mul hp.ofReal_comp using 1
    simp [gen, bg, J, Fu, embed]
    ring
  · convert! ((h.dz.mul hw).add ((h.dS.const_mul m).mul hp)).ofReal_comp using 1
    simp [gen, bg, J, Fu, embed]
    ring_nf
    simp [I_sq]

theorem lift_deriv (h : ProfileAt m T S z t) (hx : SeedAt m z x t) :
    HasDerivAt (fun s => liftWall m (T s) (S s) (z s) (x s))
      ((bg m (T t) (S t)).rhs (I*z t) (liftWall m (T t) (S t) (z t) (x t))) t := by
  have h₁ := embed_deriv h (toWall_deriv h hx)
  have h₂ := ((seed_components.mp hx).1.ofReal_comp.const_mul (-(m : ℂ))).div_const 2
  have h₃ := hasDerivAt_const t (0 : ℂ)
  have hb : ((bg m (T t) (S t)).rhs (I*z t)
      (liftWall m (T t) (S t) (z t) (x t))).2.2 = 0 := by simp [Base.rhs,bg]
  rw [← Prod.mk.eta (p := (bg m (T t) (S t)).rhs _ _), rhs_of_bg]
  rw [← Prod.mk.eta (p := ((bg m (T t) (S t)).rhs _ _).2), hb,
    mu_deriv _ _ _ _ _ h.freq h.unit]
  exact h₁.prodMk (h₂.prodMk h₃)

end Transition.Wave
