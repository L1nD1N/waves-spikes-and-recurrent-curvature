module
public import Bianchi32.Curvature
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Bianchi32.Curvature
open Set MeasureTheory Filter
open scoped Topology

/-! A clock and signed lift for the limiting curvature wall.
S is the signed s component and H stands for tanh y. All the first
derivatives below are with respect to the physical time given by the
clock. The zero of H requires no case distinction. -/

def rate (h w z t : ℝ) : ℝ := 1/(2*t*mass h w z t)
def elapsed (h w z t : ℝ) : ℝ := ∫ x in (1:ℝ)..t, rate h w z x
def S (σ z t : ℝ) : ℝ := σ * Real.sqrt (F z t)
def H (σ h w z t : ℝ) : ℝ := G h w t / S σ z t
def E (σ h w z t : ℝ) : ℝ := 1 - H σ h w z t ^ 2

variable {h w z t σ : ℝ} (a : Incoming h w z)

theorem speed_cont (hn : 0 < 2*t*mass h w z t) :
    ContinuousAt (rate h w z) t := by
  have hc : ContinuousAt (fun x => 2*x*mass h w z x) t := by
    unfold mass F G
    fun_prop
  exact (continuousAt_const (y := (1:ℝ))).div hc hn.ne'

include a
theorem rate_pos (ht : t ∈ Icc 1 (gain h w)) :
    0 < 2*t*mass h w z t := by
  have he := (positive a ht).2
  have ht' := zero_lt_one.trans_le ht.1
  positivity

theorem elapsed_deriv (ht : t ∈ Icc 1 (gain h w)) :
    HasDerivAt (elapsed h w z) (rate h w z t) t := by
  have hI : ContinuousOn (rate h w z) (uIcc 1 t) := by
    rw [uIcc_of_le ht.1]
    exact fun _ hx => (speed_cont (rate_pos a (Icc_subset_Icc_right ht.2 hx))).continuousWithinAt
  have ho : IsOpen {x | 0 < 2*x*mass h w z x} := by
    unfold mass F G
    exact isOpen_lt continuous_const (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right hI.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter ho (fun _ hx => speed_cont hx) t
      (rate_pos a ht)) (speed_cont (rate_pos a ht))

theorem time_order :
    ContinuousOn (elapsed h w z) (Icc 1 (gain h w)) ∧
    StrictMonoOn (elapsed h w z) (Icc 1 (gain h w)) ∧
    elapsed h w z 1 = 0 ∧ 0 < elapsed h w z (gain h w) := by
  have hd : DifferentiableOn ℝ (elapsed h w z) (Icc 1 (gain h w)) :=
    fun _ ht => (elapsed_deriv a ht).differentiableAt.differentiableWithinAt
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 1 (gain h w)) hd.continuousOn
    (fun x hx => by
      have hh := interior_subset hx
      rw [(elapsed_deriv a hh).deriv]
      exact div_pos zero_lt_one (rate_pos a hh))
  have hz : elapsed h w z 1 = 0 := by simp [elapsed]
  exact ⟨hd.continuousOn,hm,hz,hz ▸ hm (left_mem_Icc.mpr (gain_gt a).le)
    (right_mem_Icc.mpr (gain_gt a).le) (gain_gt a)⟩

/-- Reparametrization by the physical time of the limiting solution. -/
theorem inverse_clock :
    let T := elapsed h w z (gain h w)
    0 < T ∧ ∃ x : ℝ → ℝ, ContinuousOn x (Icc 0 T) ∧ x 0 = 1 ∧ x T = gain h w ∧
      (∀ t ∈ Icc 0 T, x t ∈ Icc 1 (gain h w)) ∧
      ∀ t ∈ Ioo 0 T, x t ∈ Ioo 1 (gain h w) ∧
        HasDerivAt x (2*x t*mass h w z (x t)) t := by
  intro T
  obtain ⟨hc,hm,hz,ht⟩ := time_order a
  let I := Icc 1 (gain h w)
  let J := Icc 0 T
  let f := elapsed h w z
  let x := Function.invFunOn f I
  have he : f '' I = J := by
    exact (hc.image_Icc_of_monotoneOn (gain_gt a).le hm.monotoneOn).trans (by rw [hz])
  have hr : ∀ t ∈ J, x t ∈ I ∧ f (x t) = t := by
    intro t ht
    rw [←he] at ht
    exact Function.invFunOn_pos ht
  have hL : x 0 = 1 := by
    rw [←hz]
    exact hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr (gain_gt a).le)
  have hR : x T = gain h w :=
    hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr (gain_gt a).le)
  have hC : ContinuousOn x J := by
    let y : J → I := fun t => ⟨x t,(hr t t.property).1⟩
    have emb := hc.domRestrict.isClosedEmbedding
      (show Function.Injective (I.domRestrict f) from fun s t he =>
         Subtype.ext (hm.injOn s.property t.property he))
    have cy : Continuous y := emb.isEmbedding.continuous_iff.mpr
      (continuous_subtype_val.congr fun t => (hr t t.property).2.symm)
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp cy)
  refine ⟨ht,x,hC,hL,hR,fun t ht => (hr t ht).1,?_⟩
  intro t ht'
  obtain ⟨hi,hf⟩ := hr t (Ioo_subset_Icc_self ht')
  have hj : J ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
  have hfix : ∀ᶠ u in 𝓝 t, f (x u) = u := by filter_upwards [hj] with u hu using (hr u hu).2
  have hu : rate h w z (x t) ≠ 0 := (div_pos zero_lt_one (rate_pos a hi)).ne'
  have hd := HasDerivAt.of_local_left_inverse (hC.continuousAt hj) (elapsed_deriv a hi) hu hfix
  refine ⟨⟨lt_of_le_of_ne hi.1 ?_,lt_of_le_of_ne hi.2 ?_⟩,by simpa [rate] using hd⟩
  · intro h1
    rw [←h1] at hf
    exact ht'.1.ne (hz.symm.trans hf)
  · intro h2
    rw [h2] at hf
    exact ht'.2.ne hf.symm

variable (hσ : σ^2 = 1)
include hσ

theorem lift_sq (ht : t ∈ Icc 1 (gain h w)) :
    S σ z t ^ 2 = F z t ∧ S σ z t ≠ 0 := by
  have hf := (positive a ht).1
  have he : S σ z t ^ 2 = F z t := by
    rw [S,mul_pow,Real.sq_sqrt hf.le,hσ,one_mul]
  exact ⟨he, fun h0 => by rw [h0] at he; linarith⟩

theorem lift_mass (ht : t ∈ Icc 1 (gain h w)) :
    E σ h w z t = mass h w z t / F z t ∧
    0 < E σ h w z t ∧ mass h w z t = S σ z t^2 * E σ h w z t := by
  obtain ⟨hs,_⟩ := lift_sq a hσ ht
  obtain ⟨hf,hn⟩ := positive a ht
  have he : E σ h w z t = mass h w z t / F z t := by
    rw [E,H,div_pow,hs,mass,sub_div,div_self hf.ne']
  rw [he,hs,mul_div_cancel₀ _ hf.ne']
  exact ⟨rfl,div_pos hn hf,rfl⟩

theorem signed_cuts :
    S σ z 1 = σ*w ∧ H σ h w z 1 = σ*h ∧
    S σ z (gain h w) = σ*|out h w| ∧
    H σ h w z (gain h w) = σ*h*(out h w/|out h w|) ∧
    (∀ x ∈ Ioo 1 (gain h w), H σ h w z x ^ 2 < h^2) := by
  have hw : 0 < w := by linarith [a.positive,a.entering]
  have hσ' : σ ≠ 0 := by intro hz; rw [hz] at hσ; norm_num at hσ
  have hl : S σ z 1 = σ*w := by
    have hu : F z 1 = w^2 := by unfold F; linarith [a.unit]
    rw [S,hu,Real.sqrt_sq_eq_abs,abs_of_pos hw]
  have hr := coordinates (den_pos a).ne' a.unit
  have hs : S σ z (gain h w) = σ*|out h w| := by
    rw [S,hr.1,Real.sqrt_sq_eq_abs]
  refine ⟨hl,?_,hs,?_,?_⟩
  · rw [H,hl,div_eq_iff (by positivity)]
    unfold G
    linear_combination -h*w*hσ
  · rw [H,hr.2,hs]
    have hn := abs_pos.mpr a.regular
    field_simp
    nlinarith only [congrArg (fun r : ℝ => h * out h w * r) hσ]
  · intro x hx
    have he := first_return a hx
    rw [←(lift_mass a hσ ⟨hx.1.le,hx.2.le⟩).1,E] at he
    linarith

/-- The three active equations of the limiting curvature wall, in physical
time and in the regular H coordinate. The identities also hold at H = 0. -/
theorem lifted_field {x : ℝ → ℝ} (ht : x t ∈ Icc 1 (gain h w))
    (hx : HasDerivAt x (2*x t*mass h w z (x t)) t) :
    let n := mass h w z (x t)
    let e := E σ h w z (x t)
    let s := S σ z (x t)
    let q := H σ h w z (x t)
    HasDerivAt (fun u => x u*z) (2*n*(x t*z)) t ∧
    HasDerivAt (fun u => S σ z (x u)) (2*(n-e)*s) t ∧
    HasDerivAt (fun u => H σ h w z (x u)) (e*(2*q-4*s)) t := by
  intro n e s q
  obtain ⟨hs,hns⟩ := lift_sq a hσ ht
  have hf := (positive a ht).1
  have he : n = s^2*e := (lift_mass a hσ ht).2.2
  have he' : n = F z (x t)*e := by rw [he]; change S σ z (x t)^2*e = _; rw [hs]
  have hF : HasDerivAt (fun u => F z (x u)) (4*(n-e)*F z (x t)) t := by
    have hh : HasDerivAt x (2*x t*n) t := hx
    convert! (((hh.pow 2).mul_const (z^2)).const_sub 1) using 1
    unfold F at he' ⊢
    norm_num
    linear_combination 4*he'
  have hS : HasDerivAt (fun u => S σ z (x u)) (2*(n-e)*s) t := by
    convert! (hF.sqrt hf.ne').const_mul σ using 1
    change 2*(n-e)*(σ*Real.sqrt (F z (x t))) = _
    have hr := Real.sqrt_pos.mpr hf
    field_simp
    linear_combination 4*σ*(n-e) * (Real.sq_sqrt hf.le)
  have hG : HasDerivAt (fun u => G h w (x u)) (2*n*(G h w (x t)-2)) t := by
    have hh : HasDerivAt x (2*x t*n) t := hx
    convert! ((hh.const_mul (2-h*w)).const_sub 2) using 1
    unfold G
    ring
  refine ⟨?_,hS,?_⟩
  · convert! hx.mul_const z using 1
    change 2*n*(x t*z) = 2*x t*n*z
    ring
  · convert! hG.div hS hns using 1
    change e*(2*(G h w (x t)/s)-4*s) =
      (2*n*(G h w (x t)-2)*s-G h w (x t)*(2*(n-e)*s))/s^2
    have hs0 : s ≠ 0 := hns
    rw [he]
    field_simp
    ring

/-- Existence of the whole signed passage, stopping at its first
positive return to H² = h². These equations are the curvature limiting
system of Lemma 7, with the two passive potentials set to zero. -/
theorem finite_passage :
    ∃ (T : ℝ) (Z s H' : ℝ → ℝ), 0 < T ∧
      ContinuousOn Z (Icc 0 T) ∧ ContinuousOn s (Icc 0 T) ∧ ContinuousOn H' (Icc 0 T) ∧
      Z 0 = z ∧ s 0 = σ*w ∧ H' 0 = σ*h ∧
      Z T = gain h w*z ∧ s T = σ*|out h w| ∧ H' T = σ*h*(out h w/|out h w|) ∧
      (∀ t ∈ Icc 0 T, Z t^2+s t^2=1 ∧ s t ≠ 0 ∧ H' t^2 < 1) ∧
      ∀ t ∈ Ioo 0 T,
        let e := 1-H' t^2
        let n := s t^2*e
        H' t^2 < h^2 ∧ HasDerivAt Z (2*n*Z t) t ∧
          HasDerivAt s (2*(n-e)*s t) t ∧ HasDerivAt H' (e*(2*H' t-4*s t)) t := by
  let T := elapsed h w z (gain h w)
  obtain ⟨hp,x,hc,h0,hT,hi,hd⟩ := inverse_clock a
  obtain ⟨s0,H0,sT,HT,strict⟩ := signed_cuts a hσ
  have cs : ContinuousOn (fun t => S σ z (x t)) (Icc 0 T) := by
    unfold S F
    fun_prop
  have cH : ContinuousOn (fun t => H σ h w z (x t)) (Icc 0 T) := by
    exact ContinuousOn.div (show ContinuousOn (fun t => G h w (x t)) (Icc 0 T) by
      unfold G; fun_prop) cs (fun t ht => (lift_sq a hσ (hi t ht)).2)
  refine ⟨T,fun t => x t*z,fun t => S σ z (x t),fun t => H σ h w z (x t),hp,
    hc.mul continuousOn_const,cs,cH,by simp [h0],by simp only [h0,s0],by simp only [h0,H0],
    by simp only [T,hT],by simp only [T,hT,sT],by simp only [T,hT,HT],?_,?_⟩
  · intro t ht
    obtain ⟨hs,hn⟩ := lift_sq a hσ (hi t ht)
    refine ⟨?_,hn,sub_pos.mp (lift_mass a hσ (hi t ht)).2.1⟩
    rw [hs,F]
    ring
  · intro t ht e n
    obtain ⟨hx,he⟩ := hd t ht
    have hu := hi t (Ioo_subset_Icc_self ht)
    have hmass : n = mass h w z (x t) := (lift_mass a hσ hu).2.2.symm
    rw [hmass]
    exact ⟨strict _ hx,lifted_field a hσ hu he⟩

end Bianchi32.Curvature
