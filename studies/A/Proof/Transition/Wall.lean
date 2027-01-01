module
public import Transition.WallMatrix
public import Transition.WallExistence

@[expose] public section
noncomputable section
namespace Transition.Wall

open scoped Matrix

/-! The exact four-dimensional Taub system at a nonzero frequency.
For any prescribed normalized scalar bases, use `Hmat_deriv` and
`solution_iff`. Here we choose such bases by existence, so the IVP and
symplectic propagation statements require no scalar solution as input. -/

variable {m κ : ℝ}

theorem continuous_waveNumber (κ : ℝ) : Continuous (waveNumber κ) := by
  unfold waveNumber
  fun_prop

def taubFrame (m κ : ℝ) : ℝ → Shear.Frame :=
  Classical.choose (frame_exists m (continuous_waveNumber κ))

theorem taubFrame_ode (m κ t : ℝ) : FrameAt m (waveNumber κ) (taubFrame m κ) t :=
  (Classical.choose_spec (frame_exists m (continuous_waveNumber κ))).2 t

theorem taubFrame_valid (m κ t : ℝ) : (taubFrame m κ t).valid :=
  frame_valid (taubFrame_ode m κ)
    (Classical.choose_spec (frame_exists m (continuous_waveNumber κ))).1 t

def matrix (m κ t : ℝ) : Mat :=
  Hmat m (taubT m t) (taubS m t) (waveNumber κ t) (taubFrame m κ t)

def inverse (m κ t : ℝ) : Mat :=
  HinvMat m (taubT m t) (taubS m t) (waveNumber κ t) (taubFrame m κ t)

theorem matrix_inverse (m : ℝ) (hκ : κ ≠ 0) (t : ℝ) :
    matrix m κ t * inverse m κ t = 1 ∧ inverse m κ t * matrix m κ t = 1 :=
  ⟨Hmat_mul_HinvMat m (taub_unit m t) (taub_profile m hκ t).freq (taubFrame_valid m κ t),
   HinvMat_mul_Hmat m (taub_unit m t) (taub_profile m hκ t).freq (taubFrame_valid m κ t)⟩

theorem matrix_deriv (m : ℝ) (hκ : κ ≠ 0) (t : ℝ) :
    HasDerivAt (matrix m κ)
      (generator m (taubT m t) (taubS m t) (waveNumber κ t) * matrix m κ t) t :=
  Hmat_deriv (taub_profile m hκ t) (taubFrame_ode m κ t)

theorem matrix_mulVec (m : ℝ) (hκ : κ ≠ 0) (t : ℝ) (c : Quad) :
    matrix m κ t *ᵥ c = H m (taubT m t) (taubS m t) (waveNumber κ t) (taubFrame m κ t) c :=
  Hmat_mulVec m (taub_unit m t) (taub_profile m hκ t).freq (taubFrame_valid m κ t) c

theorem omega_matrix (m : ℝ) (hκ : κ ≠ 0) (t : ℝ) (c d : Quad) :
    omega (matrix m κ t *ᵥ c) (matrix m κ t *ᵥ d) = Shear.wr * omega c d := by
  rw [matrix_mulVec m hκ,matrix_mulVec m hκ]
  exact omega_H m (taub_unit m t) (taub_profile m hκ t).freq (taubFrame_valid m κ t) c d

def Solves (m κ : ℝ) (y : ℝ → Quad) : Prop :=
  ∀ t, WallAt m (taubT m) (taubS m) (waveNumber κ) y t

theorem taub_fundamental (m : ℝ) (hκ : κ ≠ 0) (y : ℝ → Quad) :
    Solves m κ y ↔ ∃! c : Quad, ∀ t, y t = matrix m κ t *ᵥ c := by
  simp_rw [matrix_mulVec m hκ]
  exact solution_iff (taub_profile m hκ) (taubFrame_ode m κ) (taubFrame_valid m κ 0)

/-- The map from canonical data at s to canonical data at t. -/
def propagator (m κ s t : ℝ) : Mat := matrix m κ t * inverse m κ s

theorem propagator_self (m : ℝ) (hκ : κ ≠ 0) (s : ℝ) : propagator m κ s s = 1 :=
  (matrix_inverse m hκ s).1

theorem propagator_comp (m : ℝ) (hκ : κ ≠ 0) (s t u : ℝ) :
    propagator m κ t u * propagator m κ s t = propagator m κ s u := by
  unfold propagator
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (inverse m κ t),(matrix_inverse m hκ t).2,one_mul]

theorem propagator_solves (m : ℝ) (hκ : κ ≠ 0) (s : ℝ) (x : Quad) :
    Solves m κ (fun t => propagator m κ s t *ᵥ x) := by
  simp_rw [propagator,← Matrix.mulVec_mulVec,matrix_mulVec m hκ]
  exact fun t => H_deriv (taub_profile m hκ t) (taubFrame_ode m κ t) _

theorem Solves.evolve {y : ℝ → Quad} (hy : Solves m κ y) (hκ : κ ≠ 0) (s t : ℝ) :
    y t = propagator m κ s t *ᵥ y s := by
  obtain ⟨c,hc,_⟩ := (taub_fundamental m hκ y).mp hy
  rw [hc s,hc t,propagator,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec c,
    (matrix_inverse m hκ s).2,Matrix.one_mulVec]

theorem taub_initial_value (m : ℝ) (hκ : κ ≠ 0) (s : ℝ) (x : Quad) :
    ∃! y : ℝ → Quad, y s = x ∧ Solves m κ y := by
  refine ⟨fun t => propagator m κ s t *ᵥ x,⟨?_,propagator_solves m hκ s x⟩,?_⟩
  · simp only [propagator_self m hκ,Matrix.one_mulVec]
  · rintro y ⟨hx,hy⟩
    funext t
    rw [hy.evolve hκ s t,hx]

theorem omega_conserved {x y : ℝ → Quad} (hκ : κ ≠ 0)
    (hx : Solves m κ x) (hy : Solves m κ y) (s t : ℝ) :
    omega (x t) (y t) = omega (x s) (y s) := by
  obtain ⟨c,hc,_⟩ := (taub_fundamental m hκ x).mp hx
  obtain ⟨d,hd,_⟩ := (taub_fundamental m hκ y).mp hy
  rw [hc s,hc t,hd s,hd t,omega_matrix m hκ,omega_matrix m hκ]

theorem omega_propagator (m : ℝ) (hκ : κ ≠ 0) (s t : ℝ) (x y : Quad) :
    omega (propagator m κ s t *ᵥ x) (propagator m κ s t *ᵥ y) = omega x y := by
  have he := omega_conserved hκ (propagator_solves m hκ s x) (propagator_solves m hκ s y) s t
  simpa only [propagator_self m hκ,Matrix.one_mulVec] using he

end Transition.Wall
