module
public import Transition.Normalization
public import Transition.Longitudinal
public import Transition.Transverse
public import Transition.Radiation
public import Transition.Wall

@[expose] public section
noncomputable section
namespace Transition.Normalization
open Wall Shear Filter Real
open scoped Topology Matrix

theorem zero_pair :
    ∃ j y : ℝ → Jet,
      (∀ t, JetAt (-(exp (-t))^2) j t) ∧ (∀ t, JetAt (-(exp (-t))^2) y t) ∧
      (∀ t, bracket (j t) (y t) = wr) ∧ Long j 0 ∧ Long y wr := by
  let A (t : ℝ) := -exp (-t)^2
  have hc : Continuous A := by unfold A; fun_prop
  obtain ⟨f, hf, df⟩ := Radiation.ivp hc 1 ⟨0,1⟩
  obtain ⟨g, hg, dg⟩ := Radiation.ivp hc 1 ⟨1,0⟩
  obtain ⟨a, ha, hfa⟩ := Longitudinal.exists_pos_limit df hf
  obtain ⟨b, hgb⟩ := Longitudinal.exists_limit dg
  have hw : bracket (g 1) (f 1) = 1 := by rw [hf,hg]; norm_num [bracket]
  exact normalized_pair long_linear ha.ne' wr_ne df dg hw hfa hgb

theorem positive_pair {m : ℝ} (hm : 0 < m) :
    ∃ j y : ℝ → Jet,
      (∀ t, JetAt (m^2-exp (-t)^2) j t) ∧ (∀ t, JetAt (m^2-exp (-t)^2) y t) ∧
      (∀ t, bracket (j t) (y t) = wr) ∧ Trans m j 0 ∧ Trans m y (-leading m) := by
  obtain ⟨T, hT⟩ := (Transverse.exists_pos_limit hm).exists
  obtain ⟨f, hf, df⟩ := Radiation.oscillator m T ⟨1,m⟩
  obtain ⟨g, hg, dg⟩ := Radiation.oscillator m T ⟨0,-1⟩
  obtain ⟨a, ha, hfa⟩ := hT f df hf
  obtain ⟨b, hgb⟩ := Transverse.exists_limit hm dg
  have hw : bracket (g T) (f T) = 1 := by rw [hf,hg]; norm_num [bracket]
  exact normalized_pair (trans_linear m) ha.ne'
    (neg_ne_zero.mpr (leading_positive hm).ne') df dg hw hfa hgb

theorem scalar_basis {m : ℝ} (hm : 0 < m) :
    ∃ b : ℝ → Frame, ScalarInputs m (leading m) b ∧
      ∀ κ, 0 < κ → ∀ t, FrameAt m (waveNumber κ) (fun s => b (waveNumber κ s)) t := by
  obtain ⟨j,y,dj,dy,w,hj,hy⟩ := zero_pair
  obtain ⟨J,Y,dJ,dY,W,hJ,hY⟩ := positive_pair hm
  exact Radiation.assemble dj dy dJ dY (w 0) (W 0)
    (Longitudinal.small_of_long hj) (Longitudinal.small_of_long hy)
    (Transverse.small_of_trans hJ) (Transverse.small_of_trans hY)

/-- A single normalized basis for every positive frequency. It spans all
solutions, and the two free comparison matrices converge with independent
cuts. This fixes leading coefficients only, leaving the shear freedom
in the individual scalar bases. -/
theorem one_transition {m : ℝ} (hm : 0 < m) :
    ∃ b : ℝ → Frame, ScalarInputs m (leading m) b ∧
      ∀ κ, 0 < κ →
        (∀ y : ℝ → Quad,
          (∀ s, WallAt m (taubT m) (taubS m) (waveNumber κ) y s) ↔
            ∃! c : Quad, ∀ s, y s = H m (taubT m s) (taubS m s) (waveNumber κ s)
              (b (waveNumber κ s)) c) ∧
        ∀ χ, 0 ≤ χ → Tendsto (fun p : ℝ × ℝ => scattering m κ χ b p.1 p.2)
          atTop (𝓝 (columns (kasner m κ))) := by
  obtain ⟨b,hb,hf⟩ := scalar_basis hm
  refine ⟨b,hb,?_⟩
  intro κ hk
  exact ⟨fun _ => solution_iff (taub_profile m hk.ne') (hf κ hk)
    (hb.valid _ (waveNumber_pos hk 0)), fun _ hχ => scattering_matrix_limit hm hk hχ hb⟩

/-- Existence of an actual trajectory between the matched cuts is
equivalent to action by the finite transfer matrix. -/
theorem match_iff {m κ χ : ℝ} {b : ℝ → Frame}
    (hk : 0 < κ) (hχ : 0 ≤ χ) (hb : ScalarInputs m (leading m) b)
    (hf : ∀ t, FrameAt m (waveNumber κ) (fun s => b (waveNumber κ s)) t)
    (L R : ℝ) (u v : Coeff) :
    scattering m κ χ b L R *ᵥ u = v ↔ ∃ y : ℝ → Quad,
      (∀ s, WallAt m (taubT m) (taubS m) (waveNumber κ) y s) ∧
      F false m (zin κ L) (b (zin κ L)) u = interface (scale χ (decay m L)) (y (-L)) ∧
      F true m (zout κ R) (b (zout κ R)) v = interface (scale χ (decay m R)) (y R) := by
  let sol (c : Coeff) (s : ℝ) :=
    H m (taubT m s) (taubS m s) (waveNumber κ s) (b (waveNumber κ s)) c
  have hL (c : Coeff) : sol c (-L) = unscaled m (Real.tanh (m*(-L)))
      (Real.cosh (m*(-L)))⁻¹ (zin κ L) (b (zin κ L)) c := by
    simp only [sol,H_scaled,waveNumber,neg_neg,zin]
    rfl
  have hR (c : Coeff) : sol c R = unscaled m (Real.tanh (m*R))
      (Real.cosh (m*R))⁻¹ (zout κ R) (b (zout κ R)) c := by
    simp only [sol,H_scaled]
    rfl
  rw [scattering,transfer_iff (a := fun t => b (zin κ t)) (b := fun t => b (zout κ t))
    (L := L) (R := R) (zin_pos hk L).ne' (zout_pos hk R).ne' hχ
    (hb.valid _ (zin_pos hk L)) (hb.valid _ (zout_pos hk R))]
  constructor
  · rintro ⟨c,hl,hr⟩
    exact ⟨sol c, fun t => H_deriv (taub_profile m hk.ne' t) (hf t) c,
      by rw [hL]; exact hl, by rw [hR]; exact hr⟩
  · rintro ⟨y,hy,hl,hr⟩
    obtain ⟨c,hc,_⟩ := (solution_iff (taub_profile m hk.ne') hf
      (hb.valid _ (waveNumber_pos hk 0))).mp hy
    change ∀ t, y t = sol c t at hc
    rw [hc (-L),hL] at hl
    rw [hc R,hR] at hr
    exact ⟨c,hl,hr⟩

end Transition.Normalization
