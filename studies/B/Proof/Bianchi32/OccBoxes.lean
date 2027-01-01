module
public import Bianchi32.OccClock
public import Bianchi32.LogVol

@[expose] public section
noncomputable section
namespace Bianchi32.Occ
open BianchiZero BianchiPast BianchiAttractor Filter Set MeasureTheory Flight Metric
open scoped Topology ENNReal Real

lemma log_bounds {q : State} (h : Sector q) {B : ℝ} (hb : total q ≤ B) :
    0 ≤ mm q ∧ mm q ≤ B ∧ 0 ≤ uu q ∧ uu q ≤ B ∧ |yy q| ≤ B/2+1 := by
  obtain ⟨hm,hu,hv⟩ := walls_nonneg h.1 h.2.2 h.2.1
  have he := y_abs h.2.1
  unfold total at hb
  unfold vv at hv he
  exact ⟨hm,by linarith,hu,by linarith,by linarith⟩

lemma box {A : Set Vec} {B H M R : ℝ}
    (hB : 0 ≤ B) (hH : 0 ≤ H) (hM : 0 ≤ M) (_hR : 0 ≤ R)
    (h : ∀ x ∈ A, x ∈ positiveData ∧ mm (stateOf x) ≤ B ∧ uu (stateOf x) ≤ H ∧
        |yy (stateOf x)| ≤ M ∧ |LogVol.angle (stateOf x)| ≤ R) :
    μ A ≤ ENNReal.ofReal (√3 * (B*H*(2*M)*(2*R))) := by
  let a : Vec := ![0,0,-M,-R]
  let b : Vec := ![B,H,M,R]
  have hi : A ⊆ positiveData ∩ LogVol.coords ⁻¹' Icc a b := by
    intro x hx
    obtain ⟨hp,hm,hu,hy,hr⟩ := h x hx
    have hs : Sector (stateOf x) := ⟨(stateOf_space x).1,(stateOf_space x).2,
      mul_pos (weight_pos _) hp⟩
    obtain ⟨hm',hu',_⟩ := walls_nonneg hs.1 hs.2.2 hs.2.1
    rw [abs_le] at hy hr
    refine ⟨hp,?_,?_⟩
    · intro i
      fin_cases i
      · exact hm'
      · exact hu'
      · exact hy.1
      · exact hr.1
    · intro i
      fin_cases i
      · exact hm
      · exact hu
      · exact hy.2
      · exact hr.2
  refine (measure_mono hi).trans ((LogVol.coords_box a b).trans_eq ?_)
  change ENNReal.ofReal (√3) * (ENNReal.ofReal (B-0) * ENNReal.ofReal (H-0) *
    ENNReal.ofReal (M- -M) * ENNReal.ofReal (R- -R)) = _
  simp only [sub_zero,sub_neg_eq_add,←two_mul]
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),ENNReal.ofReal_mul
      (show 0 ≤ B * H * (2*M) by positivity),ENNReal.ofReal_mul (mul_nonneg hB hH),
      ENNReal.ofReal_mul hB]

lemma angle_bound (q : State) : |LogVol.angle q| ≤ π := by
  obtain ⟨h₁,h₂⟩ := Complex.arg_mem_Ioc (Complex.mk (zz q / √3) (ss q))
  exact abs_le.mpr ⟨h₁.le,h₂⟩

lemma total_box {A : Set Vec} {B M : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (h : ∀ x ∈ A, x ∈ positiveData ∧ total (stateOf x) ≤ B ∧ |yy (stateOf x)| ≤ M) :
    μ A ≤ ENNReal.ofReal ((4 * √3 * π) * B^2 * M) := by
  have H (x : Vec) (hx : x ∈ A) := h x hx
  have h := box (A := A) hB hB hM Real.pi_pos.le (R := π) (by
    intro x hx
    obtain ⟨hp,ht,hy⟩ := H x hx
    have hs : Sector (stateOf x) := ⟨(stateOf_space x).1,(stateOf_space x).2,
      mul_pos (weight_pos _) hp⟩
    obtain ⟨_,hm,_,hu,_⟩ := log_bounds hs ht
    exact ⟨hp,hm,hu,hy,angle_bound _⟩)
  convert! h using 2
  ring

theorem cont_m {A : Set Vec} (hp : A ⊆ positiveData) (t : ℝ) :
    ContinuousOn (fun x => mm (orbit x t)) A := by
  have hc := (continuous_apply (2:Fin 6)).comp (continuous_orbit t)
  exact (hc.continuousOn.log (fun x hx => (sector (hp hx) t).2.2.ne')).neg

theorem cont_l (t : ℝ) : Continuous (fun x => ll (orbit x t)) :=
  (((continuous_apply (5:Fin 6)).comp (continuous_orbit t)).log
    (fun x => (a_pos (orbit_path x) (orbit_pos x) t).ne')).neg

theorem cont_total {A : Set Vec} (hp : A ⊆ positiveData) (t : ℝ) :
    ContinuousOn (fun x => total (orbit x t)) A :=
  (cont_m hp t).add (continuousOn_const.mul (cont_l t).continuousOn)

theorem cont_I {A : Set Vec} (hp : A ⊆ positiveData) (t : ℝ) :
    ContinuousOn (fun x => I (orbit x t)) A := by
  have hb : Continuous (fun x => Bsq (orbit x t)) :=
    (show Continuous Bsq by unfold Bsq; fun_prop).comp (continuous_orbit t)
  have hu : Continuous (fun x => uu (orbit x t)) :=
    (hb.log (fun x => (Bsq_pos (a_pos (orbit_path x) (orbit_pos x) t)).ne')).neg.div_const _
  have hx := (continuous_apply (0:Fin 6)).comp (continuous_orbit t)
  have hz := (continuous_apply (1:Fin 6)).comp (continuous_orbit t)
  exact ((((continuousOn_const.sub hz.continuousOn).mul (cont_m hp t)).div_const _).add
    ((cont_l t).continuousOn.div_const _)).add
      (((continuousOn_const.add hx.continuousOn).mul hu.continuousOn).div_const _)

theorem seed {O : Set Data} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ (D : Set Vec) (C : ℝ), IsCompact D ∧ D ⊆ Subtype.val '' O ∧
      0 < μ D ∧ μ D < ∞ ∧ 8 ≤ C ∧ ∀ x ∈ D, total (orbit x 0) ≤ C := by
  obtain ⟨x,hx⟩ := hn
  have hu := (data_open.isOpenMap_subtype_val _ ho).mem_nhds (mem_image_of_mem _ hx)
  obtain ⟨r,hr,hD⟩ := nhds_basis_closedBall.mem_iff.mp hu
  let D := closedBall x.val r
  have hc : IsCompact D := isCompact_closedBall _ _
  have hp : D ⊆ positiveData := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hD hx
    exact y.property
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn (cont_total hp 0)
  let C := |L| + 8
  have hb : 8 ≤ C := by unfold C; linarith [abs_nonneg L]
  have ht (y : Vec) (hy : y ∈ D) : total (orbit y 0) ≤ C := by
    have h := hL _ hy
    rw [Real.norm_eq_abs] at h
    unfold C
    linarith [le_abs_self L,le_abs_self (total (orbit y 0))]
  refine ⟨D,C,hc,hD,?_,?_,hb,ht⟩
  · apply pos_of_ne_zero
    intro he
    have he' := (withDensity_apply_eq_zero' measurable_density.ennreal_ofReal.aemeasurable).mp he
    apply (measure_closedBall_pos volume x.val hr).ne'
    apply measure_mono_null _ he'
    exact fun y hy => ⟨(ENNReal.ofReal_pos.mpr (density_pos (hp hy))).ne',hy⟩
  · refine (total_box (B := C) (M := C) (by linarith) (by linarith) ?_).trans_lt
      ENNReal.ofReal_lt_top
    intro y hy
    have h := ht _ hy
    have hy' := (log_bounds (sector (hp hy) _) h).2.2.2.2
    rw [orbit_zero] at h hy'
    exact ⟨hp hy,h,by linarith⟩

end Bianchi32.Occ
