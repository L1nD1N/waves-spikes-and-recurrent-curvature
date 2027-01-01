module
public import Transition.WallFrame
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Wall

/-! A basis of scalar solutions gives a basis of all wall solutions.
Wronskian normalization is required at only one time. No Bessel-function
asymptotics or general ODE existence theorem enters this argument. -/

def JetAt (a : ℝ) (j : ℝ → Shear.Jet) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (j s).val) (j t).rate t ∧
  HasDerivAt (fun s => (j s).rate) (a * (j t).val) t

structure FrameAt (m : ℝ) (z : ℝ → ℝ) (b : ℝ → Shear.Frame) (t : ℝ) : Prop where
  zeroJ : JetAt (-(z t)^2) (fun s => (b s).zero.J) t
  zeroY : JetAt (-(z t)^2) (fun s => (b s).zero.Y) t
  transJ : JetAt (m^2-(z t)^2) (fun s => (b s).trans.J) t
  transY : JetAt (m^2-(z t)^2) (fun s => (b s).trans.Y) t

variable {a m t t₀ : ℝ} {S T z : ℝ → ℝ} {b : ℝ → Shear.Frame}
  {j k : ℝ → Shear.Jet} {y : ℝ → Quad}

theorem JetAt.combine (hj : JetAt a j t) (hk : JetAt a k t) (u v : ℝ) :
    JetAt a (fun s => Shear.Pair.eval ⟨j s,k s⟩ u v) t := by
  refine ⟨(hj.1.const_mul u).add (hk.1.const_mul v),?_⟩
  convert! (hj.2.const_mul u).add (hk.2.const_mul v) using 1
  simp only [Shear.Pair.eval]
  ring

theorem JetAt.wronskian (hj : JetAt a j t) (hk : JetAt a k t) :
    HasDerivAt (fun s => Shear.bracket (j s) (k s)) 0 t := by
  convert! (hj.1.mul hk.2).sub (hj.2.mul hk.1) using 1
  ring

theorem frame_valid (hb : ∀ s, FrameAt m z b s) (hw : (b t₀).valid) (t : ℝ) :
    (b t).valid := by
  have h₀ (s : ℝ) := (hb s).zeroJ.wronskian (hb s).zeroY
  have h₁ (s : ℝ) := (hb s).transJ.wronskian (hb s).transY
  constructor
  · exact (is_const_of_deriv_eq_zero (fun s => (h₀ s).differentiableAt)
      (fun s => (h₀ s).deriv) t t₀).trans hw.1
  · exact (is_const_of_deriv_eq_zero (fun s => (h₁ s).differentiableAt)
      (fun s => (h₁ s).deriv) t t₀).trans hw.2

theorem expand_seed (hb : FrameAt m z b t) (c : Quad) :
    SeedAt m z (fun s => asQuad (Shear.expand (b s) c)) t := by
  have hu := hb.zeroJ.combine hb.zeroY (c 0) (c 1)
  have hv := hb.transJ.combine hb.transY (c 2) (c 3)
  exact seed_components.mpr ⟨hu.1,hu.2,hv.1,hv.2⟩

theorem H_deriv (h : ProfileAt m T S z t) (hb : FrameAt m z b t) (c : Quad) :
    WallAt m T S z (fun s => H m (T s) (S s) (z s) (b s) c) t :=
  toWall_deriv h (expand_seed hb c)

theorem Hinv_deriv (h : ProfileAt m T S z t) (hb : FrameAt m z b t)
    (hy : WallAt m T S z y t) :
    HasDerivAt (fun s => Hinv m (T s) (S s) (z s) (b s) (y s)) 0 t := by
  let x := fun s => asSeed (fromWall m (T s) (S s) (z s) (y s))
  obtain ⟨hu,hu',hv,hv'⟩ := seed_components.mp (fromWall_deriv h hy)
  have hU : JetAt (-(z t)^2) (fun s => (x s).U) t := ⟨hu,hu'⟩
  have hV : JetAt (m^2-(z t)^2) (fun s => (x s).V) t := ⟨hv,hv'⟩
  rw [quad_deriv]
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [neg_zero,zero_div] using! (hb.zeroY.wronskian hU).neg.div_const Shear.wr
  · simpa only [zero_div] using! (hb.zeroJ.wronskian hU).div_const Shear.wr
  · simpa only [neg_zero,zero_div] using! (hb.transY.wronskian hV).neg.div_const Shear.wr
  · simpa only [zero_div] using! (hb.transJ.wronskian hV).div_const Shear.wr

/-- Every solution is a unique linear combination of the four columns.
It suffices that both scalar pairs have Wronskian −2/π at t₀. -/
theorem solution_iff (h : ∀ s, ProfileAt m T S z s) (hb : ∀ s, FrameAt m z b s)
    (hw : (b t₀).valid) :
    (∀ s, WallAt m T S z y s) ↔
      ∃! c : Quad, ∀ s, y s = H m (T s) (S s) (z s) (b s) c := by
  constructor
  · intro hy
    let c := fun s => Hinv m (T s) (S s) (z s) (b s) (y s)
    have hd (s : ℝ) : HasDerivAt c 0 s := Hinv_deriv (h s) (hb s) (hy s)
    have hc (s : ℝ) : c t₀ = c s :=
      is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t₀ s
    refine ⟨c t₀,fun s => ?_,fun d he => ?_⟩
    · rw [hc s]
      exact (H_Hinv m (h s).unit (h s).freq (frame_valid hb hw s) (y s)).symm
    · dsimp [c]
      rw [he t₀,Hinv_H m (h t₀).unit (h t₀).freq hw]
  · rintro ⟨c,he,_⟩ s
    rw [funext he]
    exact H_deriv (h s) (hb s) c

end Transition.Wall
