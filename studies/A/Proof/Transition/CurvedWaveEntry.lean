module
public import Transition.CurvedBase

@[expose] public section
noncomputable section
namespace Transition.Curved
open Passage Tilt Wall Set Filter
open scoped Real Topology

/-! Matching the Weyl test mode at the incoming cut. We freeze the
four coordinates p, d, z w and ρ/z, then reconstruct the two remaining
components with the actual background constraints. -/

def initial (L κ : ℝ) (a : Base ℝ) : Uniform.Space :=
  let a₀ := ref (3/2) (-L)
  Uniform.pack (a.toComplex.fromCoords (freq κ)
    (a₀.toComplex.coords (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) (-L)))))

def canonical (κ t : ℝ) : Vec ℂ :=
  let y := Wave.data κ t
  let z := waveNumber κ t
  ![y 0,y 1,(z*y 2 : ℝ),(y 3/z : ℝ)]

variable {L κ t : ℝ}

private theorem ref_W (t : ℝ) : (ref (3/2) t).toComplex.U 3 ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  change (3:ℝ)/2 * taubS (3/2) t ≠ 0
  exact mul_ne_zero (by norm_num) (inv_ne_zero (Real.cosh_pos _).ne')

private theorem ref_pivot (t : ℝ) : (ref (3/2) t).toComplex.pivot ≠ 0 := by
  simpa [Base.pivot,ref,Base.e,Base.toComplex] using ref_W t

theorem canonical_coords (κ t : ℝ) :
    (ref (3/2) t).toComplex.coords (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t)) =
      canonical κ t := by
  have hs : ((taubS (3/2) t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.cosh_pos _).ne')
  rw [modelWave,Uniform.pack.symm_apply_apply]
  funext i
  fin_cases i <;> simp [canonical,Base.coords,ref,Base.toComplex,Uniform.taub,
    modelAug,Wave.embed,fromWall_eq]
  field_simp
  ring

theorem initial_coords (L κ : ℝ) (a : Base ℝ) (hw : a.toComplex.U 3 ≠ 0) :
    a.toComplex.coords (Uniform.pack.symm (initial L κ a)) = canonical κ (-L) := by
  rw [initial,Uniform.pack.symm_apply_apply,Base.coords_fromCoords _ _ hw,canonical_coords]

theorem initial_admissible (L κ : ℝ) (a : Base ℝ) (hv : a.toComplex.pivot ≠ 0) :
    a.toComplex.Admissible (freq κ) (Uniform.pack.symm (initial L κ a)) := by
  rw [initial,Uniform.pack.symm_apply_apply]
  exact a.toComplex.fromCoords_admissible _ hv _

theorem ref_admissible (hk : 0 < κ) (t : ℝ) :
    (ref (3/2) t).toComplex.Admissible (freq κ)
      (Uniform.pack.symm (modelWave (3/2) κ (Wave.data κ) t)) := by
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  have he' := Complex.exp_ne_zero (-(t:ℂ))
  rw [modelWave,Uniform.pack.symm_apply_apply]
  constructor
  · simp [Base.balance,Base.lin,Base.coeff,Base.e,ref,Base.toComplex,Uniform.taub,
      modelAug,Wave.embed,fromWall_eq,freq,mix,dot,J,waveNumber]
    field_simp
    ring
  · simp [Base.primitive,Base.e,ref,Base.toComplex,modelAug,Wave.embed,freq,waveNumber]
    ring

theorem initial_ref (L : ℝ) (hk : 0 < κ) :
    initial L κ (ref (3/2) (-L)) = modelWave (3/2) κ (Wave.data κ) (-L) := by
  rw [initial,Base.fromCoords_coords _ _ (ref_W _) (ref_pivot _) (ref_admissible hk _),
    Uniform.pack.apply_symm_apply]

private theorem entry_continuous (κ : ℝ) (v : Vec ℂ) (p : Points)
    (hv : (decode p).toComplex.pivot ≠ 0) :
    ContinuousAt (fun z : Points => (decode z).toComplex.fromCoords (freq κ) v) p := by
  have hp : ContinuousAt (fun z => (decode z).toComplex.pivot) p := by
    simp only [Base.pivot,Base.e,Base.toComplex,decode]
    fun_prop
  unfold Base.fromCoords
  refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk ?_ ?_)
  · rw [continuousAt_pi]
    intro i
    fin_cases i
    · exact continuousAt_const
    · refine ContinuousAt.div ?_ hp hv
      simp only [Base.yNumerator,Base.e,Base.toComplex,decode]
      fun_prop
    · simp [Base.e,Base.toComplex,decode]
      fun_prop
    · simp [Base.toComplex,decode]
      fun_prop
  · simp only [Base.toComplex,decode]
    fun_prop
  · exact continuousAt_const

private theorem pack_limit {α : Type} {l : Filter α} {x : α → Aug ℂ} {y : Aug ℂ}
    (h : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => Uniform.pack (x i)) l (𝓝 (Uniform.pack y)) := by
  have hc : Continuous Uniform.pack := Uniform.pack.toLinearMap.continuous_of_finiteDimensional
  exact (hc.tendsto y).comp h

theorem initial_limit {a : ℕ → Base ℝ} {l : Filter ℕ} (hk : 0 < κ)
    (ha : Tendsto (fun i => point (a i)) l (𝓝 (point (ref (3/2) (-L))))) :
    Tendsto (fun i => initial L κ (a i)) l (𝓝 (modelWave (3/2) κ (Wave.data κ) (-L))) := by
  have he := entry_continuous κ (canonical κ (-L)) (point (ref (3/2) (-L))) (ref_pivot _)
  rw [← initial_ref L hk]
  simp only [initial,canonical_coords]
  have he' := he.tendsto.comp ha
  simp only [Function.comp_def,decode_point] at he'
  exact pack_limit he'

end Transition.Curved
