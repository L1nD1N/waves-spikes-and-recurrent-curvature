module
public import Transition.CurvedBase
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Wall

/-! ## Taub reference jets for the Weyl projection

The lifted wall coordinates are (f,b,p). At zero tilt spatial
differentiation multiplies f by i z. Only the real phase contributes
to the four entries used by the diagonal curvature variations.
-/

theorem ref_motion (t : ℝ) :
    let m := (3/2 : ℝ)
    let T := taubT m t
    let H := m * taubS m t
    let a := Weyl.speed m T
    let q := ref m t
    state q = backgroundJet a H ∧
    (motion q).1 0 = -(H^2) ∧
    (motion q).1 3 / H = -m*T ∧
    (motion q).2.2 = 0 ∧
    4*lapseD q = -(3+a^2+H^2) := by
  intro m T H a q
  have hp : H ≠ 0 := (show 0 < (3/2:ℝ) * (Real.cosh (3/2*t))⁻¹ by positivity).ne'
  have hu : q.U = ![-m*T,0,0,H] := rfl
  have he : q.e = 0 := by simp [q,ref,Base.e]
  have hn : q.N = 0 := rfl
  have hb : q.B = F q.U 0 := by simp [Base.B,he,hn,unmix,mix]
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [state,twist,hu,hn,he,backgroundJet,a,Weyl.speed,neg_mul]
  · simp [motion,hb,hu,F]
  · rw [div_eq_iff hp]
    simp [motion,hb,hu,F]
  · simp [motion,he]
  · simp [lapseD,Base.M,hu,hn,dot,a,Weyl.speed]
    ring

private theorem ref_spatial (m κ t : ℝ) (v : Aug ℂ) :
    spatial (ref m t) κ v = (Complex.I * waveNumber κ t) • v.1 := by
  have he : (ref m t).toComplex.e = 0 := by simp [ref,Base.toComplex,Base.e]
  have hw : freq κ * (ref m t).toComplex.c = Complex.I * waveNumber κ t := by
    simp [freq,waveNumber,ref,Base.toComplex]
    ring
  rw [spatial,he,zero_smul,sub_zero,hw]

theorem model_real (m : ℝ) {κ : ℝ} (hk : 0 < κ) (t : ℝ) (y : Quad) :
    let T := taubT m t
    let H := m * taubS m t
    let a := Weyl.speed m T
    let z := waveNumber κ t
    let q := ref m t
    let v := modelAug m T (taubS m t) z y
    let w := perturb q κ v false
    w.1 0 = y 1 ∧
    w.1 3 / H = (H*y 0+z*y 2) / H ∧
    -w.2.2 2 = z^2*y 0 ∧
    w.2.2 1 / H = z*y 3 / H ∧
    4*varLapse v false = -2*a*y 0+2*H*y 3/z := by
  dsimp only
  simp [perturb,ref_spatial,part,modelAug,Wave.embed,varLapse,fromWall_eq,Weyl.speed,
    add_comm,div_eq_mul_inv]
  have hz := (waveNumber_pos hk t).ne'
  constructor <;> field_simp
  ring

theorem model_imag (m κ t : ℝ) (y : Quad) :
    let H := m * taubS m t
    let q := ref m t
    let v := modelAug m (taubT m t) (taubS m t) (waveNumber κ t) y
    let w := perturb q κ v true
    w.1 0 = 0 ∧ w.1 3 / H = 0 ∧ -w.2.2 2 = 0 ∧ w.2.2 1 / H = 0 ∧
    4*varLapse v true = 0 := by
  dsimp only
  simp [perturb,ref_spatial,part,modelAug,Wave.embed,varLapse,div_eq_mul_inv]

theorem ref_real {κ : ℝ} (hk : 0 < κ) (t : ℝ) :
    let m := (3/2 : ℝ)
    let T := taubT m t
    let H := m * taubS m t
    let a := Weyl.speed m T
    let z := waveNumber κ t
    let y := Wave.data κ t
    let q := ref m t
    let v := Uniform.pack.symm (modelWave m κ (Wave.data κ) t)
    let w := perturb q κ v false
    w.1 0 = y 1 ∧
    w.1 3 / H = (H*y 0+z*y 2) / H ∧
    -w.2.2 2 = z^2*y 0 ∧
    w.2.2 1 / H = z*y 3 / H ∧
    4*varLapse v false = -2*a*y 0+2*H*y 3/z := by
  simp only [modelWave,LinearEquiv.symm_apply_apply]
  exact model_real (3/2) hk t (Wave.data κ t)

theorem ref_imag {κ : ℝ} (_hk : 0 < κ) (t : ℝ) :
    let m := (3/2 : ℝ)
    let H := m * taubS m t
    let q := ref m t
    let v := Uniform.pack.symm (modelWave m κ (Wave.data κ) t)
    let w := perturb q κ v true
    w.1 0 = 0 ∧ w.1 3 / H = 0 ∧ -w.2.2 2 = 0 ∧ w.2.2 1 / H = 0 ∧
    4*varLapse v true = 0 := by
  simp only [modelWave,LinearEquiv.symm_apply_apply]
  exact model_imag (3/2) κ t (Wave.data κ t)

end Transition.Curved
