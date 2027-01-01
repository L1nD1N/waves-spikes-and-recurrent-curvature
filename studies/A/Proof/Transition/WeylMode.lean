module
public import Transition.WeylRatio
public import Transition.Crest
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Weyl
open Real

/-! # Exact projection of a transverse wall solution

The output here uses the normalized electric and magnetic variations
in WeylProfile and the elementary order-three-halves solution in Crest.
-/

theorem de_scale (a q da H Y k : ℝ) :
    de a q (k*da) (k*H) (k*Y) = k • de a q da H Y := by
  ext <;> dsimp [de,dj] <;> ring

theorem dm_scale (a q da H X k : ℝ) :
    dm a q (k*da) (k*H) (k*X) = k • dm a q da H X := by
  ext <;> dsimp [dm,dj] <;> ring

theorem DF_scale (a q k : ℝ) (u v : Triple) :
    DF a q (k • u) (k • v) = k * DF a q u v := by
  dsimp [DF,dot]
  ring

theorem DG_scale (a q k : ℝ) (u v : Triple) :
    DG a q (k • u) (k • v) = k * DG a q u v := by
  dsimp [DG,dot]
  ring

theorem DJ_scale (a q k : ℝ) (u v : Triple) :
    DJ a q (k • u) (k • v) = k * DJ a q u v := by
  dsimp [DJ,dot]
  ring

theorem dRead_scale (s : Degree) (a q da H Y X k : ℝ) :
    dRead s a q (k*da) (k*H) (k*Y) (k*X) = k * dRead s a q da H Y X := by
  simp only [dRead, de_scale, dm_scale, DF_scale, DG_scale, DJ_scale]
  cases s <;> dsimp only [rate] <;> ring

theorem contrast_scale (s : Degree) (a q m T da H Y X p k : ℝ) :
    contrast s a q m T (k*da) (k*H) (k*Y) (k*X) (k*p) =
      k * contrast s a q m T da H Y X p := by
  rw [contrast, contrast, dRead_scale]
  simp only [project, dClock, de_scale, dm_scale, DF_scale]
  ring

/-- Raw amplitude A for a wall state y = (p,p',w,ρ). The spatial
gradient variation is m S p + z w. -/
def amplitude (s : Degree) (m T S z : ℝ) (y : Wall.Quad) :=
  let h := m*S
  h * contrast s (speed m T) (h^2) m T (y 1)
    ((h*y 0 + z*y 2)/h) (z^2*y 0) (z*y 3/h) (y 0)

def transverse (s : Degree) (T S z : ℝ) : ℝ :=
  amplitude s (3/2) T S z
    (Wall.toWall (3/2) T S z ![0,0,Crest.V z,Crest.Vdot z])

/-- Continuous coordinates at both ends. The frequency correction r
denotes (1+T) z²/S². -/
def regular (s : Degree) (T S z r : ℝ) : ℝ :=
  let m := (3/2:ℝ)
  let p := longitudinal T (psi z)
  contrast s (speed m T) ((m*S)^2) m T
    (velocity m T S (psi z) (omega z))
    (-T*psi z + T*(r*cos z/m)) (z^2*p) (T*(r*psi z/m)) p

theorem scaled_amplitude (s : Degree) (m T S z γ : ℝ) (y : Wall.Quad) (hg : γ ≠ 0) :
    amplitude s m T S z y =
      (m*S*γ) * contrast s (speed m T) ((m*S)^2) m T (y 1 / γ)
        ((m*S*y 0 + z*y 2)/(m*S*γ)) (z^2*(y 0 / γ)) (z*y 3/(m*S*γ)) (y 0 / γ) := by
  rw [amplitude, mul_assoc (m*S) γ, ← contrast_scale _ _ _ _ _ _ _ _ _ _ γ]
  congr 1
  congr 1 <;> field_simp

private theorem seed_scale {z γ T S : ℝ} (hz : 0 < z) (hs : S ≠ 0)
    (hg : γ * (1+T) * (z*√z) = S) :
    Crest.V z = γ * (1+T) * psi z / S ∧
    Crest.Vdot z = γ * (1+T) * (3/2*psi z - omega z) / S := by
  have hp := Real.sqrt_pos.mpr hz
  have hv : Crest.V z = γ * (1+T) * psi z / S := by
    change psi z / (z*√z) = _
    field_simp
    rw [← hg]
    ring
  refine ⟨hv, ?_⟩
  rw [Crest.Vdot,hv,omega]
  field_simp
  rw [← hg]
  ring_nf
  rw [Real.sq_sqrt hz.le]
  ring

theorem transverse_regular (s : Degree) {T S z r γ : ℝ}
    (ht : S^2+T^2 = 1) (hs : S ≠ 0) (hz : 0 < z) (hg : γ ≠ 0)
    (hc : γ * (1+T) * (z*√z) = S) (hr : r*S^2 = (1+T)*z^2) :
    transverse s T S z = (3/2*S*γ) * regular s T S z r := by
  obtain ⟨hv,hd⟩ := seed_scale hz hs hc
  have h := modal_inputs (by norm_num : (3/2:ℝ) ≠ 0) hs hz.ne' hg ht (psi z) (omega z)
  dsimp only at h
  have hh : freeH (3/2) T S (omega z) = r*cos z/(3/2) := by
    unfold freeH omega
    field_simp
    linear_combination -cos z * hr
  have hx : freeX (3/2) T S z (psi z) = r*psi z/(3/2) := by
    unfold freeX
    field_simp
    linear_combination -psi z * hr
  rw [transverse, hv, hd, scaled_amplitude _ _ _ _ _ γ _ hg, h.1, h.2.1,
      h.2.2.1, h.2.2.2.1, wallH, wallX, hh, hx]
  rfl

end Transition.Weyl

