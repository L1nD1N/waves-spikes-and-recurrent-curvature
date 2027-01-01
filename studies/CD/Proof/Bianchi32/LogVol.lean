module
public import Bianchi32.LogVolDet
public import Bianchi32.JacBase
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
namespace Bianchi32.LogVol
open BianchiZero BianchiPast BianchiAttractor Set Filter MeasureTheory
open scoped ENNReal Real

/-! The volume identity and its box estimates. Only the polar radius
zero set can be missed by the principal-argument chart. It is contained
in the null hyperplane where the third ratio is zero. -/

theorem ae_nonzero : ∀ᵐ d : Vec ∂μ, d 2 ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  apply withDensity_absolutelyContinuous
  rw [volume_pi]
  exact Measure.pi_hyperplane _ _ _

theorem ae_image : chart '' domain =ᵐ[μ] positiveData := by
  filter_upwards [ae_nonzero] with d hd
  constructor
  · rintro ⟨x,_,rfl⟩
    exact chart_pos x
  · intro hp
    exact ⟨coords d,coords_mem hp hd,chart_coords hp⟩

theorem density_det {x : Vec} (hx : x ∈ domain) :
    |(dChart x).det| * density (chart x) = √3 := by
  have ha := A_pos x
  have hl := L_pos x
  rw [det_chart hx,abs_of_pos (by positivity),density,weight_chart hx,
    show chart x 3 = L x from rfl]
  field_simp

theorem measure_chart {s : Set Vec} (hs : MeasurableSet s) (h : s ⊆ domain) :
    μ (chart '' s) = ENNReal.ofReal (√3) * volume s := by
  rw [μ,withDensity_apply',lintegral_image_eq_lintegral_abs_det_fderiv_mul
    volume hs (f' := dChart) (fun _ hx => (deriv_chart (h hx)).hasFDerivWithinAt)
    (chart_injOn.mono h),←setLIntegral_const]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [←ENNReal.ofReal_mul (abs_nonneg _),density_det (h hx)]

/-- The measure μ is exactly ordinary logarithmic volume times √3,
with the natural positive-radius restriction. -/
theorem restrict_eq_map :
    μ.restrict positiveData = ENNReal.ofReal (√3) • (volume.restrict domain).map chart := by
  ext s hs
  rw [Measure.restrict_apply hs,smul_apply,smul_eq_mul,
    Measure.map_apply continuous_chart.measurable hs,Measure.restrict_apply' measurableSet_domain,
    ←measure_chart ((continuous_chart.measurable hs).inter measurableSet_domain) inter_subset_right,
    image_preimage_inter]
  apply measure_congr
  filter_upwards [ae_image] with x hx
  exact and_congr_right (fun _ => hx.symm)

theorem map_coords :
    (μ.restrict positiveData).map coords = ENNReal.ofReal (√3) • volume.restrict domain := by
  have he : coords ∘ chart =ᵐ[volume.restrict domain] id := by
    filter_upwards [ae_restrict_mem measurableSet_domain] with x hx
    exact coords_chart hx
  rw [restrict_eq_map,Measure.map_smul _ measurable_coords.aemeasurable,
    Measure.map_map measurable_coords continuous_chart.measurable,Measure.map_congr he,Measure.map_id]

/-- The target set may be arbitrary, including nonmeasurable sets. -/
theorem coords_bound (s : Set Vec) :
    μ (positiveData ∩ coords ⁻¹' s) ≤ ENNReal.ofReal (√3) * volume s := by
  rw [inter_comm,←Measure.restrict_apply' data_open.measurableSet]
  apply (Measure.le_map_apply measurable_coords.aemeasurable s).trans
  rw [map_coords,smul_apply,smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_apply_le _ _) _

theorem coords_box (a b : Vec) :
    μ (positiveData ∩ coords ⁻¹' Icc a b) ≤ ENNReal.ofReal (√3) *
      (ENNReal.ofReal (b 0-a 0) * ENNReal.ofReal (b 1-a 1) *
        ENNReal.ofReal (b 2-a 2) * ENNReal.ofReal (b 3-a 3)) := by
  simpa only [Real.volume_Icc_pi,Fin.prod_univ_four] using coords_bound (Icc a b)

theorem coords_integral {f : Vec → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ d in positiveData, f (coords d) ∂μ =
      ENNReal.ofReal (√3) * ∫⁻ x in domain, f x := by
  rw [←lintegral_map hf measurable_coords,map_coords,lintegral_smul_measure,smul_eq_mul]

end Bianchi32.LogVol
