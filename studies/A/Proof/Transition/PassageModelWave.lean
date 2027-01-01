module
public import Transition.PassageBase

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Wall
open scoped Matrix Real Topology

/-! The exact four-dimensional Taub solution lifted into the six
augmented coordinates (f,b,p). The second primitive is the physical
p and the first is −m U/2 in inverse oscillator coordinates. -/

variable {m κ L t : ℝ} {y : ℝ → Quad} {Q : ℝ → Uniform.Op}

def modelAug (m T S z : ℝ) (v : Quad) : Aug ℂ :=
  (Wave.embed m S z v, -(m:ℂ) * (fromWall m T S z v 0) / 2, v 0)

def modelWave (m κ : ℝ) (y : ℝ → Quad) (t : ℝ) : Uniform.Space :=
  Uniform.pack (modelAug m (taubT m t) (taubS m t) (waveNumber κ t) (y t))

private theorem primitive_rate (m T S z : ℝ) (v : Quad) :
    -dot (Wave.bg m T S).U (Wave.embed m S z v) / 2 =
      -(m:ℂ) * (fromWall m T S z v 1) / 2 := by
  simp [dot,Wave.bg,Wave.embed,fromWall_eq]
  ring

private theorem to_bg (m t : ℝ) :
    (Base.toComplex ⟨Uniform.taub m t,1,0,0⟩) = Wave.bg m (taubT m t) (taubS m t) := by
  simp [Base.toComplex,Wave.bg,Uniform.taub]
  funext i
  fin_cases i <;> simp

private theorem model_action (m κ t : ℝ) (v : Quad) :
    let T := taubT m t
    let S := taubS m t
    let z := waveNumber κ t
    Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ t
      (Uniform.pack (modelAug m T S z v)) =
    Uniform.pack (Wave.gen m T S z (Wave.embed m S z v),
      -(m:ℂ) * (fromWall m T S z v 1) / 2, v 1) := by
  dsimp only
  rw [Uniform.model,fourierGenerator,add_apply,
    smul_apply,Uniform.principal_pack,Uniform.reference,Uniform.block_pack,
    to_bg,← map_smul,← map_add,← primitive_rate]
  simp [waveNumber,modelAug,Base.augLower,Wave.gen,Wave.bg,Base.e,unmix,mix,Wave.embed]

theorem modelWave_deriv (hk : 0 < κ)
    (hy : WallAt m (taubT m) (taubS m) (waveNumber κ) y t) :
    HasDerivAt (modelWave m κ y) (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s))
      κ t (modelWave m κ y t)) t := by
  have hp := taub_profile m hk.ne' t
  have hf := Wave.embed_deriv hp hy
  have hu := (seed_components.mp (fromWall_deriv hp hy)).1
  have hb := (hu.ofReal_comp.const_mul (-(m : ℂ))).div_const 2
  have hd := (wall_components.mp hy).1.ofReal_comp
  let pack := Uniform.pack.toLinearMap.toContinuousLinearMap.restrictScalars ℝ
  simp only [modelWave,model_action]
  exact pack.hasFDerivAt.comp_hasDerivAt t (hf.prodMk (hb.prodMk hd))

/-- The given normalized propagator agrees with the lifted wall solution
at every time, by the zero-defect case of the comparison estimate. -/
theorem modelWave_transfer (hk : 0 < κ)
    (hQ : IsTransfer (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ) Q (-L) L)
    (hy : ∀ s, WallAt m (taubT m) (taubS m) (waveNumber κ) y s)
    (ht : t ∈ Set.Icc (-L) L) :
    Q t (modelWave m κ y (-L)) = modelWave m κ y t := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Uniform.model_continuous m κ (Set.Icc (-L) L))
  have he := energyBound_of_norm_le (a := -L) (b := L)
    (A := Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ)
    (fun s hs => hK s (Set.Ico_subset_Icc_self hs))
  have hs : SolvesOn (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ)
      (modelWave m κ y) (-L) L := SolvesOn.of_hasDerivAt fun s _ => modelWave_deriv hk (hy s)
  have heq := SolvesOn.norm_sub_le he he (δ := 0) le_rfl (by simp)
    (hQ.solves (modelWave m κ y (-L))) hs (by rw [hQ.initial]; rfl) ht
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using heq

end Transition.Passage
