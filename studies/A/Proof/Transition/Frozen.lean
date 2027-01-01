module
public import Transition.WallProfile
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace Transition.Frozen
open Wall Set

/-! The continuous extension in frequency of the reference cut equations.
This is a calculation with four real amplitudes. We make no assertion about
the physical homogeneous mode or its gauge and integration constants. -/

variable {m t L : ℝ} {x y : ℝ → Quad}

def H (m t : ℝ) : ℝ := m * taubS m t

theorem H_pos (hm : 0 < m) (t : ℝ) : 0 < H m t :=
  mul_pos hm (inv_pos.mpr (Real.cosh_pos _))

theorem dH (m t : ℝ) : HasDerivAt (H m) (-m * taubT m t * H m t) t := by
  convert! (taub_profile m one_ne_zero t).dS.const_mul m using 1
  unfold H
  ring

/-- Raw cut coordinates (p,d,N_w,β₁) give (q,d,r,χ), where
r = N_w/H, q = p+r and χ = Hβ₁. -/
def ofCut (m t : ℝ) (y : Quad) : Quad :=
  ![y 0 + y 2 / H m t, y 1, y 2 / H m t, H m t * y 3]

def toCut (m t : ℝ) (x : Quad) : Quad :=
  ![x 0 - x 2, x 1, H m t * x 2, x 3 / H m t]

theorem ofCut_toCut (hm : 0 < m) (t : ℝ) (x : Quad) :
    ofCut m t (toCut m t x) = x := by
  funext i
  fin_cases i <;> simp [ofCut, toCut, (H_pos hm t).ne', mul_div_cancel_left₀, mul_div_cancel₀]

theorem toCut_ofCut (hm : 0 < m) (t : ℝ) (y : Quad) :
    toCut m t (ofCut m t y) = y := by
  funext i
  fin_cases i <;> simp [ofCut, toCut, (H_pos hm t).ne', mul_div_cancel_left₀, mul_div_cancel₀]

def rhs (m t : ℝ) (x : Quad) : Quad :=
  ![x 1, -2 * H m t ^ 2 * x 0, 0, -H m t ^ 2 * (2 * x 0 - x 2)]

def SolvesAt (m : ℝ) (x : ℝ → Quad) (t : ℝ) : Prop :=
  HasDerivAt x (rhs m t (x t)) t

theorem components :
    SolvesAt m x t ↔
      HasDerivAt (fun s => x s 0) (x t 1) t ∧
      HasDerivAt (fun s => x s 1) (-2 * H m t ^ 2 * x t 0) t ∧
      HasDerivAt (fun s => x s 2) 0 t ∧
      HasDerivAt (fun s => x s 3) (-H m t ^ 2 * (2 * x t 0 - x t 2)) t :=
  quad_deriv

/-- Before freezing, the correction is quadratic in the local frequency. -/
def correction (m t : ℝ) (x : Quad) : Quad :=
  ![x 3 / H m t ^ 2, -(x 0 - x 2), x 3 / H m t ^ 2, 0]

theorem ofCut_deriv (hm : 0 < m) {κ : ℝ}
    (hy : RawAt m (taubT m) (taubS m) (waveNumber κ) y t) :
    let v := fun s => ofCut m s (y s)
    HasDerivAt v (rhs m t (v t) + waveNumber κ t ^ 2 • correction m t (v t)) t := by
  obtain ⟨hp, hd, hn, hb⟩ := raw_components.mp hy
  have hh := (H_pos hm t).ne'
  have hr := hn.div (dH m t) hh
  dsimp only
  rw [quad_deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert! hp.add hr using 1
    simp [rhs, correction, ofCut]
    field_simp
    ring
  · convert! hd using 1
    simp [rhs, correction, ofCut]
    field_simp
    unfold H
    ring
  · convert! hr using 1
    simp [rhs, correction, ofCut]
    field_simp
    ring
  · convert! (dH m t).mul hb using 1
    simp [rhs, correction, ofCut]
    field_simp
    unfold H
    ring

theorem rhs_limit (m t : ℝ) (v : Quad) :
    Filter.Tendsto (fun κ => rhs m t v + waveNumber κ t ^ 2 • correction m t v)
      (nhds 0) (nhds (rhs m t v)) := by
  have hc : Continuous (fun κ => rhs m t v + waveNumber κ t ^ 2 • correction m t v) :=
    continuous_const.add (((continuous_id.mul continuous_const).pow 2).smul continuous_const)
  simpa [waveNumber] using hc.tendsto 0

theorem ofCut_zero (hm : 0 < m)
    (hy : RawAt m (taubT m) (taubS m) (waveNumber 0) y t) :
    SolvesAt m (fun s => ofCut m s (y s)) t := by
  simpa [SolvesAt, waveNumber] using ofCut_deriv hm hy

theorem toCut_zero (hm : 0 < m) (hx : SolvesAt m x t) :
    RawAt m (taubT m) (taubS m) (waveNumber 0) (fun s => toCut m s (x s)) t := by
  obtain ⟨hq, hd, hr, hc⟩ := components.mp hx
  have hh := (H_pos hm t).ne'
  rw [raw_components]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [sub_zero] using! hq.sub hr
  · convert! hd using 1
    simp [waveNumber, toCut, H]
    ring
  · convert! ((dH m t).mul hr) using 1
    simp [waveNumber, toCut]
    ring
  · convert! hc.div (dH m t) hh using 1
    simp [toCut]
    field_simp
    unfold H
    ring

/-! The two solutions for q are tanh(mt) and mt tanh(mt) - 1.
Their Wronskian is m. The other two constants are r and χ-d-mTr. -/

def G (m t : ℝ) : ℝ := m * t * taubT m t - 1
def B (m t : ℝ) : ℝ := taubT m t + m * t * taubS m t ^ 2
def a (m t : ℝ) : ℝ := taubT m t * B m t + taubS m t ^ 2 * G m t

theorem wronskian (m t : ℝ) :
    taubT m t * B m t - taubS m t ^ 2 * G m t = 1 := by
  unfold B G
  linear_combination taub_unit m t

theorem dG (m t : ℝ) : HasDerivAt (G m) (m * B m t) t := by
  have hp := taub_profile m one_ne_zero t
  convert! (((hasDerivAt_id' t).const_mul m).mul hp.dT).sub_const 1 using 1
  unfold B
  ring

theorem dB (m t : ℝ) :
    HasDerivAt (B m) (-2 * m * taubS m t ^ 2 * G m t) t := by
  have hp := taub_profile m one_ne_zero t
  convert! hp.dT.add (((hasDerivAt_id' t).const_mul m).mul (hp.dS.pow 2)) using 1
  simp only [G, Pi.pow_apply]
  ring

def velocity (m t : ℝ) (u : Quad) : ℝ :=
  m * (taubS m t ^ 2 * u 0 + B m t * u 1)

def frame (m t : ℝ) (u : Quad) : Quad :=
  ![taubT m t * u 0 + G m t * u 1, velocity m t u, u 2,
    u 3 + velocity m t u + m * taubT m t * u 2]

def coeff (m t : ℝ) (v : Quad) : Quad :=
  ![B m t * v 0 - G m t * (v 1 / m),
    taubT m t * (v 1 / m) - taubS m t ^ 2 * v 0, v 2,
    v 3 - v 1 - m * taubT m t * v 2]

theorem frame_coeff (hm : 0 < m) (t : ℝ) (v : Quad) :
    frame m t (coeff m t v) = v := by
  have hd : velocity m t (coeff m t v) = v 1 := by
    simp [velocity, coeff]
    field_simp
    linear_combination v 1 * wronskian m t
  unfold frame
  rw [hd]
  funext i
  fin_cases i <;> simp [coeff]
  · linear_combination v 0 * wronskian m t
  · ring

theorem frame_solves (m t : ℝ) (u : Quad) :
    SolvesAt m (fun s => frame m s u) t := by
  have hp := taub_profile m one_ne_zero t
  have hd : HasDerivAt (fun s => velocity m s u)
      (-2 * H m t ^ 2 * frame m t u 0) t := by
    convert! (((hp.dS.pow 2).mul_const (u 0)).add ((dB m t).mul_const (u 1))).const_mul m using 1
    simp [H, frame]
    ring
  rw [components]
  refine ⟨?_, hd, hasDerivAt_const _ _, ?_⟩
  · convert! (hp.dT.mul_const (u 0)).add ((dG m t).mul_const (u 1)) using 1
    simp [frame, velocity]
    ring
  · convert! (hd.const_add (u 3)).add ((hp.dT.const_mul m).mul_const (u 2)) using 1
    simp [frame, H]
    ring

theorem coeff_constant (hm : 0 < m) (hx : SolvesAt m x t) :
    HasDerivAt (fun s => coeff m s (x s)) 0 t := by
  obtain ⟨hq, hd, hr, hc⟩ := components.mp hx
  have hp := taub_profile m one_ne_zero t
  rw [quad_deriv]
  refine ⟨?_, ?_, hr, ?_⟩
  · convert! ((dB m t).mul hq).sub ((dG m t).mul (hd.div_const m)) using 1
    simp [H]
    field_simp
    ring
  · convert! (hp.dT.mul (hd.div_const m)).sub ((hp.dS.pow 2).mul hq) using 1
    simp [H]
    field_simp
    ring
  · convert! (hc.sub hd).sub ((hp.dT.const_mul m).mul hr) using 1
    simp [H]
    ring

/-- Every initial datum gives a unique real solution on the whole line. -/
theorem exists_unique (hm : 0 < m) (t₀ : ℝ) (v : Quad) :
    ∃! x : ℝ → Quad, x t₀ = v ∧ ∀ t, SolvesAt m x t := by
  refine ⟨fun t => frame m t (coeff m t₀ v), ⟨frame_coeff hm t₀ v,
    fun t => frame_solves m t _⟩, ?_⟩
  rintro x ⟨hi, hx⟩
  have hd (s : ℝ) := coeff_constant hm (hx s)
  funext t
  have he : coeff m t₀ (x t₀) = coeff m t (x t) :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t₀ t
  rw [hi] at he
  rw [he, frame_coeff hm]

/-- Initial data determine every solution even on a single closed window. -/
theorem propagate (hm : 0 < m) {s u : ℝ}
    (hx : ∀ t ∈ Icc s u, SolvesAt m x t) (ht : t ∈ Icc s u) :
    x t = frame m t (coeff m s (x s)) := by
  let c := fun t => coeff m t (x t)
  have hc : ∀ t ∈ Icc s u, HasDerivAt c 0 t :=
    fun t h => coeff_constant hm (hx t h)
  have he : c t = c s :=
    constant_of_has_deriv_right_zero
      (fun v hv => (hc v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hc v (Ico_subset_Icc_self hv)).hasDerivWithinAt) t ht
  change x t = frame m t (c s)
  rw [← he]
  exact (frame_coeff hm _ _).symm

/-- Symmetric-window transfer in the order (q,d,r,χ). -/
def transfer (m L : ℝ) (v : Quad) : Quad :=
  let q := -a m L * v 0 - (2 * taubT m L * G m L / m) * v 1
  let d := -2 * m * taubS m L ^ 2 * B m L * v 0 - a m L * v 1
  ![q, d, v 2, v 3 + d - v 1 + 2 * m * taubT m L * v 2]

theorem frame_transfer (hm : 0 < m) (L : ℝ) (v : Quad) :
    frame m L (coeff m (-L) v) = transfer m L v := by
  have ht : taubT m (-L) = -taubT m L := by
    simp [taubT, Real.tanh_eq_sinh_div_cosh, neg_div]
  have hs : taubS m (-L) = taubS m L := by simp [taubS]
  have hB : B m (-L) = -B m L := by
    rw [B, ht, hs, B]
    ring
  have hG : G m (-L) = G m L := by
    rw [G, ht, G]
    ring
  funext i
  fin_cases i <;> simp [frame, velocity, coeff, transfer, a, ht, hs, hB, hG]
  · ring
  · field_simp
    ring
  · field_simp
    ring

theorem determinant (hm : 0 < m) (L : ℝ) :
    (-a m L) ^ 2 -
      (-(2 * taubT m L * G m L / m)) * (-2 * m * taubS m L ^ 2 * B m L) = 1 := by
  unfold a
  field_simp
  linear_combination
    (taubT m L * B m L - taubS m L ^ 2 * G m L + 1) * wronskian m L

theorem endpoint (hm : 0 < m) (hL : 0 ≤ L)
    (hx : ∀ t ∈ Icc (-L) L, SolvesAt m x t) :
    x L = transfer m L (x (-L)) := by
  rw [propagate hm hx (right_mem_Icc.mpr (neg_le_self hL)), frame_transfer hm]

/-- An endpoint pair lies on the explicit graph iff it is realized by a
solution on the window. The forward construction works for all real times. -/
theorem graph (hm : 0 < m) (hL : 0 ≤ L) (v w : Quad) :
    (∃ x : ℝ → Quad, x (-L) = v ∧ x L = w ∧ ∀ t ∈ Icc (-L) L, SolvesAt m x t) ↔
      w = transfer m L v := by
  constructor
  · rintro ⟨x, rfl, rfl, hx⟩
    exact endpoint hm hL hx
  · rintro rfl
    obtain ⟨x, ⟨hi, hx⟩, _⟩ := exists_unique hm (-L) v
    exact ⟨x, hi, by rw [endpoint hm hL (fun t _ => hx t), hi], fun t _ => hx t⟩

/-- Equivalent graph stated directly for the continued cut system in
(p,d,N_w,β₁). Neither dilation to (w,ρ) nor a physical zero mode enters. -/
theorem cut_graph (hm : 0 < m) (hL : 0 ≤ L) (v w : Quad) :
    (∃ y : ℝ → Quad, y (-L) = v ∧ y L = w ∧
        ∀ t ∈ Icc (-L) L, RawAt m (taubT m) (taubS m) (waveNumber 0) y t) ↔
      ofCut m L w = transfer m L (ofCut m (-L) v) := by
  rw [← graph hm hL]
  constructor
  · rintro ⟨y, rfl, rfl, hy⟩
    exact ⟨fun s => ofCut m s (y s), rfl, rfl, fun t ht => ofCut_zero hm (hy t ht)⟩
  · rintro ⟨x, hi, ho, hx⟩
    refine ⟨fun s => toCut m s (x s), ?_, ?_, fun t ht => toCut_zero hm (hx t ht)⟩
    · simp only [hi, toCut_ofCut hm]
    · simp only [ho, toCut_ofCut hm]

end Transition.Frozen
