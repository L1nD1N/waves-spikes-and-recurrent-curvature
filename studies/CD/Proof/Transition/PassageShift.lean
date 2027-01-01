module
public import Transition.PassageBase
import Transition.JointCompact

@[expose] public section
noncomputable section
namespace Transition.Passage
open Shear Crossover Filter
open scoped Matrix Real Topology

/-! The common shift and dilation are applied before free entry and
after free readout. The frequency is held positive at each finite cut. -/

variable {m : ℝ} {b : ℝ → Frame}

private def complexShift (ℓ η : ℝ) (c : Tilt.Vec ℂ) : Tilt.Vec ℂ :=
  ![c 0+ℓ*c 1,c 1,η*c 2,c 3/η]

private lemma shift_colored (ℓ η : ℝ) (u : Coeff) :
    complexShift ℓ η (colored u) = colored (Shear.normalize ℓ η u) := by
  ext i
  fin_cases i <;> simp [complexShift,colored,Shear.normalize]

private lemma coefficients_shift (m ℓ η : ℝ) (g : Frame) (y : Tilt.Vec ℂ) :
    coefficients m (rescaled ℓ η g) y = complexShift ℓ η (coefficients m g y) := by
  ext i
  fin_cases i <;> simp [coefficients,rescaled,shift,complexShift] <;> ring

private lemma send_shift (m κ ℓ η : ℝ) (a d : Tilt.Base ℝ) (i o : Frame)
    (P : Uniform.Op) (u : Coeff) :
    send false m κ a d (rescaled ℓ η i) (rescaled ℓ η o) P u =
      complexShift ℓ η (send false m κ a d i o P (restore ℓ η u)) := by
  simp only [send,enter,leave,expand_rescaled,coefficients_shift]

theorem scaledTransfer_ref (h : Joint.Basis m b) {κ : ℝ} (hk : 0 < κ)
    (L : ℝ) (P : Uniform.Op)
    (hP : ∀ u, send false m κ (ref m (-L)) (ref m L) (b (zin κ L)) (b (zout κ L)) P u =
      colored (Shear.scattering m κ 0 b L L *ᵥ u)) :
    ∀ u, scaledTransfer m κ L b (ref m (-L)) (ref m L) P u =
      colored (Joint.scaledAt m b κ L *ᵥ u) := by
  intro u
  rw [scaledTransfer,change,change,send_shift,hP,shift_colored,Joint.scaledAt,
    scaled_apply m _ _ _ hk (h.scalar.valid _ (zin_pos hk L)) (h.scalar.valid _ (zout_pos hk L))]

variable {κ : ℕ → ℝ} {l : Filter ℕ}

private lemma jet_at_positive {a z : ℝ} {u : ℕ → ℝ} {g : ℝ → Jet}
    (hg : Wall.JetAt a (fun s => g (Wall.waveNumber 1 s)) (-Real.log z))
    (hz : 0 < z) (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun i => (g (u i)).val) l (𝓝 (g z).val) ∧
    Tendsto (fun i => (g (u i)).rate) l (𝓝 (g z).rate) := by
  have ht := (hu.log hz.ne').neg
  have hp := hu.eventually (lt_mem_nhds hz)
  constructor
  · have he := hg.1.continuousAt.tendsto.comp ht
    simp only [Wall.waveNumber,one_mul,neg_neg,Real.exp_log hz] at he
    refine he.congr' ?_
    filter_upwards [hp] with i hi
    simp only [Function.comp_apply,neg_neg,Real.exp_log hi]
  · have he := hg.2.continuousAt.tendsto.comp ht
    simp only [Wall.waveNumber,one_mul,neg_neg,Real.exp_log hz] at he
    refine he.congr' ?_
    filter_upwards [hp] with i hi
    simp only [Function.comp_apply,neg_neg,Real.exp_log hi]

private theorem normalized_positive (h : Joint.Basis m b) (L t : ℝ)
    {K : ℝ} (hK : 0 < K) (hk : Tendsto κ l (𝓝 K)) :
    Tendsto (fun i => normalized m (κ i) L b (zin (κ i) t)) l
      (𝓝 (normalized m K L b (zin K t))) := by
  have hz : Tendsto (fun i => zin (κ i) t) l (𝓝 (zin K t)) := hk.mul_const _
  have hx : Tendsto (fun i => zin (κ i) L) l (𝓝 (zin K L)) := hk.mul_const _
  have hd := h.ode 1 one_pos (-Real.log (zin K t))
  have hp := zin_pos hK t
  obtain ⟨hJ,hJd⟩ := jet_at_positive (g := fun z => (b z).zero.J) hd.zeroJ hp hz
  obtain ⟨hY,hYd⟩ := jet_at_positive (g := fun z => (b z).zero.Y) hd.zeroY hp hz
  obtain ⟨hj,hjd⟩ := jet_at_positive (g := fun z => (b z).trans.J) hd.transJ hp hz
  obtain ⟨hy,hyd⟩ := jet_at_positive (g := fun z => (b z).trans.Y) hd.transY hp hz
  have hη : Tendsto (fun i => (κ i)^m) l (𝓝 (K^m)) :=
    hk.rpow_const (Or.inl hK.ne')
  have hn := (Real.rpow_pos_of_pos hK m).ne'
  have hℓ : Tendsto (fun i => Joint.phaseAt (zin (κ i) L)) l (𝓝 (Joint.phaseAt (zin K L))) :=
    ((((tendsto_const_nhds (x := (1:ℝ))).min hx).log
      (lt_min zero_lt_one (zin_pos hK L)).ne').const_mul wr).const_sub 0
  simp only [normalized,table,one_mul,div_one]
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr ?_) (tendsto_pi_nhds.mpr ?_)
  · intro j
    fin_cases j
    · exact hJ
    · exact hY.sub (hℓ.mul hJ)
    · exact hj.div hη hn
    · exact hη.mul hy
  · intro j
    fin_cases j
    · exact hJd
    · exact hYd.sub (hℓ.mul hJd)
    · exact hjd.div hη hn
    · exact hη.mul hyd

/-- At fixed t, the ratio (κ exp t)^m / κ^m is independent of κ.
The longitudinal logarithms differ by exactly L-t below the cutoff. -/
private lemma normalized_low_eq (m L t : ℝ) (b : ℝ → Frame) {u : ℝ}
    (hu : 0 < u) (hs : zin u L ≤ 1) :
    let z := zin u t
    let r := Real.exp t ^ m
    let H := (localPair 0 b z).Y
    let J := (b z).zero.J
    let j := jAt m b z
    let y := yAt m b z
    normalized m u L b z =
      (![J.val,H.val+wr*(L-t)*J.val,r*j.val,y.val/r],
       ![J.rate,H.rate+wr*(L-t)*J.rate,r*(j.rate-m*j.val),(y.rate+m*y.val)/r]) := by
  have he : L-t = Real.log (zin u L) - Real.log (zin u t) := by
    simp only [zin,Real.log_mul hu.ne' (Real.exp_pos _).ne',Real.log_exp]
    ring
  have hr : zin u t ^ m = u^m * Real.exp t ^ m :=
    Real.mul_rpow hu.le (Real.exp_pos t).le
  have hp := Real.rpow_pos_of_pos hu m
  have hq := Real.rpow_pos_of_pos (Real.exp_pos t) m
  simp only [normalized,table,change,Joint.phaseAt,min_eq_right hs,one_mul,div_one]
  ext i
  · fin_cases i
    · rfl
    · exact shift_difference_val he 0 b
    · simp [jAt,regular,rescaled,hr]
      field_simp
    · simp [yAt,singular,rescaled,hr]
      field_simp
  · fin_cases i
    · rfl
    · exact shift_difference_rate he 0 b
    · simp [jAt,regular,rescaled,hr]
      field_simp
      ring
    · simp [yAt,singular,rescaled,hr]
      field_simp
      ring

private theorem normalized_zero (h : Joint.Basis m b) (L t : ℝ)
    (hk : ∀ᶠ i in l, 0 < κ i) (ht : Tendsto κ l (𝓝 0)) :
    ∃ T : Table, Tendsto (fun i => normalized m (κ i) L b (zin (κ i) t)) l (𝓝 T) := by
  obtain ⟨B,hb⟩ := h.near
  have hl : Tendsto (fun i => zin (κ i) L) l (𝓝 0) := by
    simpa only [zin,zero_mul] using ht.mul_const (Real.exp L)
  have hz : Tendsto (fun i => zin (κ i) t) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hk.mono fun _ hi => zin_pos hi _⟩
    simpa only [zin,zero_mul] using ht.mul_const (Real.exp t)
  let r := Real.exp t ^ m
  let v := star m (leading m)
  let A := leading m
  let T : Table := (![1,B+wr*(L-t)*1,r*v,(-A)/r],
    ![0,wr+wr*(L-t)*0,r*(0-m*v),(0+m*(-A))/r])
  let g := fun i =>
    let z := zin (κ i) t
    let H := (localPair 0 b z).Y
    let J := (b z).zero.J
    let j := jAt m b z
    let y := yAt m b z
    ((![J.val,H.val+wr*(L-t)*J.val,r*j.val,y.val/r],
       ![J.rate,H.rate+wr*(L-t)*J.rate,r*(j.rate-m*j.val),(y.rate+m*y.val)/r]) : Table)
  have hg : Tendsto g l (𝓝 T) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr ?_) (tendsto_pi_nhds.mpr ?_)
    · intro i
      fin_cases i
      · exact hb.J.comp hz
      · exact (hb.H.comp hz).add ((hb.J.comp hz).const_mul (wr*(L-t)))
      · exact (hb.j.comp hz).const_mul r
      · exact (hb.y.comp hz).div_const r
    · intro i
      fin_cases i
      · exact hb.Jd.comp hz
      · exact (hb.Hd.comp hz).add ((hb.Jd.comp hz).const_mul (wr*(L-t)))
      · exact ((hb.jd.comp hz).sub ((hb.j.comp hz).const_mul m)).const_mul r
      · exact ((hb.yd.comp hz).add ((hb.y.comp hz).const_mul m)).div_const r
  refine ⟨T,hg.congr' ?_⟩
  filter_upwards [hk,hl.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  exact (normalized_low_eq m L t b hi hi'.le).symm

theorem normalized_limit (h : Joint.Basis m b) (L t : ℝ) (κ : ℕ → ℝ)
    (f : Ultrafilter ℕ) (hk : ∀ᶠ i in (f : Filter ℕ), 0 < κ i)
    (hs : ∀ᶠ i in (f : Filter ℕ), κ i ≤ 1) :
    ∃ T : Table, Tendsto (fun i => normalized m (κ i) L b (zin (κ i) t)) (f : Filter ℕ) (𝓝 T) := by
  obtain ⟨K,hK,ht⟩ := Joint.bounded_limit (u := κ) (a := 0) (b := 1)
    ((hk.and hs).mono fun _ hi => ⟨hi.1.le,hi.2⟩)
  rcases hK.1.eq_or_lt with hz | hp
  · subst K
    exact normalized_zero h L t hk ht
  · exact ⟨_,normalized_positive h L t hp ht⟩

end Transition.Passage
