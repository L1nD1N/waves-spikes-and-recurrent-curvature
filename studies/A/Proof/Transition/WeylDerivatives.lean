module
public import Transition.WeylProfile
public import Transition.WallProfile

@[expose] public section
noncomputable section
namespace Transition.Weyl

/-! # Differentiating the background and spatial corrections

The diagonal inputs include the spatial Hessian and curl terms.
Their derivatives need not vanish when the background terms do.
-/

def spatial (u : ℝ) : Triple := (0,u/2,-u/2)
def diagE (a h Y : ℝ) := electric a (h^2) + spatial Y
def diagB (a h X : ℝ) := h • (magnetic a (h^2) - spatial X)

variable {a h X Y L : ℝ → ℝ} {da H x y t l : ℝ}

private theorem background_derivs (ha : HasDerivAt a da t) (hh : HasDerivAt h (h t*H) t) :
    HasDerivAt (fun s => j (a s) ((h s)^2)) (dj (a t) ((h t)^2) da H) t ∧
    HasDerivAt (fun s => b (a s)) (da/2) t ∧
    HasDerivAt (fun s => d (a s)) (-da/2) t ∧
    HasDerivAt (fun s => (h s)^2/2) ((h t)^2 * H) t := by
  refine ⟨?_,?_,?_,?_⟩
  · convert (((ha.pow 2).const_sub 1).fun_sub (hh.pow 2)).div_const 4 using 1
    · rfl
    unfold dj
    ring
  · exact (ha.sub_const 1).div_const 2
  · exact (ha.add_const 1).neg.div_const 2
  · convert (hh.pow 2).div_const 2 using 1
    norm_num
    ring

private theorem spatial_deriv (hy : HasDerivAt Y y t) :
    HasDerivAt (fun s => spatial (Y s)) (spatial y) t :=
  (hasDerivAt_const _ _).prodMk ((hy.div_const 2).prodMk (hy.neg.div_const 2))

theorem electric_deriv (ha : HasDerivAt a da t) (hh : HasDerivAt h (h t*H) t)
    (hy : HasDerivAt Y y t) :
    HasDerivAt (fun s => diagE (a s) (h s) (Y s)) (de (a t) ((h t)^2) da H y) t := by
  obtain ⟨hj,hb,hd,hq⟩ := background_derivs ha hh
  have he := (hj.neg.fun_sub hq).prodMk
    (((hb.fun_mul (hj.fun_add hd)).fun_add hq).prodMk
      ((hd.fun_mul (hj.fun_add hb)).fun_sub hq))
  convert he.fun_add (spatial_deriv hy) using 1
  · rfl
  ext <;> dsimp [de, spatial] <;> ring

theorem magnetic_deriv (ha : HasDerivAt a da t) (hh : HasDerivAt h (h t*H) t)
    (hx : HasDerivAt X x t) (hz : X t = 0) :
    HasDerivAt (fun s => diagB (a s) (h s) (X s))
      (h t • dm (a t) ((h t)^2) da H x) t := by
  obtain ⟨hj,hb,hd,_⟩ := background_derivs ha hh
  have hm := ((hb.fun_sub hd).div_const 2).prodMk
    ((((hj.fun_sub (hb.const_mul 2)).fun_add hd).div_const 2).prodMk
      ((hb.fun_sub hj).div_const 2))
  convert hh.smul (hm.fun_sub (spatial_deriv hx)) using 1
  · rfl
  rw [hz]
  ext <;> dsimp [dm,magnetic,spatial] <;> ring

/-- Both normalized trace derivatives and the curvature-clock derivative
for arbitrary differentiable scalar inputs in the two spatial directions. -/
theorem diagonal_derivs (s : Degree) (ha : HasDerivAt a da t) (hh : HasDerivAt h (h t*H) t)
    (hy : HasDerivAt Y y t) (hx : HasDerivAt X x t) (hl : HasDerivAt L l t)
    (hy₀ : Y t = 0) (hx₀ : X t = 0) (hf : 0 < F (a t) ((h t)^2)) :
    let E := fun r => diagE (a r) (h r) (Y r)
    let B := fun r => diagB (a r) (h r) (X r)
    HasDerivAt (fun r => read s (E r) (B r))
      (h t * dRead s (a t) ((h t)^2) da H y x) t ∧
    HasDerivAt (fun r => Real.log (K (E r) (B r)) - L r)
      (dClock (a t) ((h t)^2) da H y x l) t := by
  intro E B
  have h₀ : spatial 0 = 0 := by simp [spatial]
  have he : E t = electric (a t) ((h t)^2) := by simp [E,diagE,hy₀,h₀]
  have hb : B t = h t • magnetic (a t) ((h t)^2) := by simp [B,diagB,hx₀,h₀]
  have hp : 0 < K (E t) (B t) := by rw [he,hb,K_profile]; exact hf
  have du := electric_deriv ha hh hy
  have dv := magnetic_deriv ha hh hx hx₀
  rw [← first_profile,← clock_profile,← he,← hb]
  exact ⟨read_deriv s du dv hp,clock_deriv du dv hp hl⟩

/-- Log of the fourth power of the lapse up to an additive constant. -/
def logLapse (m t : ℝ) := -(4+m^2)*t + 2 * Real.log (Real.cosh (m*t))

theorem logLapse_deriv (m t : ℝ) :
    HasDerivAt (logLapse m) (-(3+(speed m (Wall.taubT m t))^2+(m*Wall.taubS m t)^2)) t := by
  have he : HasDerivAt (fun s => m*s) m t := by
    simpa using (hasDerivAt_id' t).const_mul m
  have hl := ((Real.hasDerivAt_cosh (m*t)).comp t he).log (Real.cosh_pos _).ne'
  have hu := Wall.taub_unit m t
  rw [Wall.taubT,Real.tanh_eq_sinh_div_cosh] at hu
  convert ((hasDerivAt_id' t).const_mul (-(4+m^2))).fun_add (hl.const_mul 2) using 1
  · rfl
  simp only [speed,Wall.taubT,Real.tanh_eq_sinh_div_cosh,Function.comp_apply]
  linear_combination -m^2 * hu

theorem time_derivs (s : Degree) (m t : ℝ)
    (hf : 0 < F (speed m (Wall.taubT m t)) ((m*Wall.taubS m t)^2)) :
    let A := fun r => speed m (Wall.taubT m r)
    let H₀ := fun r => m*Wall.taubS m r
    let E := fun r => diagE (A r) (H₀ r) 0
    let B := fun r => diagB (A r) (H₀ r) 0
    HasDerivAt (fun r => read s (E r) (B r))
      (H₀ t*dRead s (A t) ((H₀ t)^2) (-(H₀ t)^2) (-m*Wall.taubT m t) 0 0) t ∧
    HasDerivAt (fun r => Real.log (K (E r) (B r)) - logLapse m r)
      (clockRate (A t) ((H₀ t)^2) m (Wall.taubT m t)) t := by
  intro A H₀ E B
  have h := Wall.taub_profile m (one_ne_zero : (1:ℝ) ≠ 0) t
  have ha : HasDerivAt A (-(H₀ t)^2) t := by
    convert (h.dT.const_mul m).const_sub 1 using 1
    · rfl
    dsimp [H₀]
    ring
  have hh : HasDerivAt H₀ (H₀ t * (-m*Wall.taubT m t)) t := by
    convert h.dS.const_mul m using 1
    dsimp [H₀]
    ring
  exact diagonal_derivs s ha hh (hasDerivAt_const t 0) (hasDerivAt_const t 0)
    (logLapse_deriv m t) rfl rfl hf

end Transition.Weyl

