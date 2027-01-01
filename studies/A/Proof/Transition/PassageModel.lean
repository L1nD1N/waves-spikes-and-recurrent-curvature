module
public import Transition.PassageModelWave
public import Transition.PassagePreserveBase

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Tilt Wall
open scoped Matrix Real Topology

/-! Identification of the normalized six-mode propagation on the
reference background with the finite four-coefficient scattering map.
Both readouts agree because the lifted endpoint is admissible. -/

variable {m κ L t : ℝ} {Q : ℝ → Uniform.Op} {b : ℝ → Frame}

private theorem ref_W (hm : 0 < m) (t : ℝ) :
    (ref m t).toComplex.U 3 ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  change m * taubS m t ≠ 0
  exact mul_ne_zero hm.ne' (inv_ne_zero (Real.cosh_pos _).ne')

private theorem ref_pivot (hm : 0 < m) (t : ℝ) :
    (ref m t).toComplex.pivot ≠ 0 := by
  simpa [Base.pivot,ref,Base.e,Base.toComplex] using ref_W hm t

private theorem coefficients_out (m : ℝ) (g : Frame) (hg : g.valid) (v : Coeff) :
    coefficients m g (embed (free true m (expand g v))) = colored v := by
  calc
    _ = colored (Shear.read g (expand g v)) := by
      funext i
      fin_cases i <;> simp [coefficients,embed,free,colored,Shear.read,bracket] <;> ring
    _ = colored v := by rw [read_expand hg]

private theorem fromCoords_physical (hm : 0 < m) (hk : 0 < κ) (t : ℝ) (s : State) :
    (ref m t).toComplex.fromCoords (freq κ) (embed s) =
      modelAug m (taubT m t) (taubS m t) (waveNumber κ t) (physical (waveNumber κ t) s) := by
  have hz : ((waveNumber κ t : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (waveNumber_pos hk _).ne'
  have hm' := Complex.ofReal_ne_zero.mpr hm.ne'
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  have hs' := Complex.ofReal_ne_zero.mpr (show taubS m t ≠ 0 from
    inv_ne_zero (Real.cosh_pos _).ne')
  have he' := Complex.exp_ne_zero (-(t:ℂ))
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · funext i
    fin_cases i <;> simp [Base.fromCoords,Base.yNumerator,Base.pivot,Base.e,ref,Base.toComplex,
      Uniform.taub,embed,modelAug,Wave.embed,physical,freq]
    all_goals simp [waveNumber]
    all_goals field_simp
    all_goals first | exact Or.inl trivial | ring
  · simp [Base.fromCoords,ref,Base.toComplex,Uniform.taub,embed,modelAug,fromWall_eq,physical]
    field_simp
    ring

private theorem interface_one (x : Quad) (a : ℝ) : interface (scale 0 a) x = x := by
  funext i
  fin_cases i <;> simp [interface,scale]

private theorem at_cut (hm : 0 < m) (hk : 0 < κ) {out : Bool} {g : Frame}
    {v : Coeff} {y : ℝ → Quad}
    (hy : Shear.F out m (waveNumber κ t) g v = y t) :
    modelWave m κ y t =
      Uniform.pack ((ref m t).toComplex.fromCoords (freq κ) (embed (free out m (expand g v)))) := by
  rw [fromCoords_physical hm hk]
  unfold Shear.F at hy
  rw [hy,modelWave]

theorem send_model (h : Joint.Basis m b) (hL : 0 ≤ L) (hk : 0 < κ)
    (hQ : IsTransfer (Uniform.model (Uniform.taub m) (fun s => Real.exp (-s)) κ) Q (-L) L)
    (hi : Bool) (u : Coeff) :
    send hi m κ (ref m (-L)) (ref m L) (b (zin κ L)) (b (zout κ L)) (Q L) u =
      colored (Shear.scattering m κ 0 b L L *ᵥ u) := by
  let v := Shear.scattering m κ 0 b L L *ᵥ u
  obtain ⟨y,hy,hin,hout⟩ :=
    (Normalization.match_iff hk (χ := 0) le_rfl h.scalar (h.ode κ hk) L L u v).mp rfl
  rw [interface_one] at hin hout
  have he : enter m κ (ref m (-L)) (b (zin κ L)) u = modelWave m κ y (-L) := by
    refine (at_cut h.pos hk (out := false) (g := b (zin κ L)) (v := u) ?_).symm
    simpa only [waveNumber,neg_neg,zin] using hin
  have ho := at_cut h.pos hk (out := true) (g := b (zout κ L)) (v := v) (y := y) (t := L) hout
  have hq := modelWave_transfer hk hQ hy (Set.right_mem_Icc.mpr
    (show -L ≤ L by linarith))
  rw [send,he,hq,ho,leave]
  have hv := (ref m L).toComplex.fromCoords_admissible (freq κ)
    (ref_pivot h.pos L) (embed (free true m (expand (b (zout κ L)) v)))
  rw [retrieve_pack hi hk.ne' (Real.exp_pos _).ne' hv,
    Base.coords_fromCoords _ _ (ref_W h.pos L)]
  exact coefficients_out m _ (h.scalar.valid _ (zout_pos hk L)) v

end Transition.Passage
