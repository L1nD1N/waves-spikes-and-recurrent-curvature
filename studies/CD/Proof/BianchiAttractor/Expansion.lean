module
public import BianchiAttractor.Euler

@[expose] public section
noncomputable section
namespace BianchiAttractor
open BianchiZero BianchiPast Set Filter Metric
open scoped Topology

open MeasureTheory
open scoped ENNReal NNReal

variable {F : Vec → Vec} {S U : Set Vec} {d c B T r : ℝ} {k : ℝ≥0}

def near (S : Set Vec) (y : Vec) (r : ℝ) := ∃ x ∈ S, dist y x ≤ r

/-- An accumulated error envelope for fixed final time. -/
def errorAt (k : ℝ≥0) (B d t : ℝ) := d*k*B*Real.exp ((k+1)*t)

lemma error_step (hk : LipschitzOnWith k F U) (hd : 0 < d)
    (hs : S ⊆ U) (hb : ∀ x ∈ S, ‖F x‖ ≤ B) (hB : 0 ≤ B)
    (hf : forward F S) {t : ℝ} (ht : 0 ≤ t) {y : Vec} (hy : y ∈ U)
    (hne : near S y (errorAt k B d t)) :
    near S (step F d y) (errorAt k B d (t+d)) := by
  obtain ⟨x,hx,hxy⟩ := hne
  obtain ⟨g,hg,hg',hm⟩ := hf x hx
  have he := truncation hd hk hs hb hg' hm
  rw [hg] at he
  refine ⟨g d,hm d hd.le,(dist_triangle _ (step F d x) _).trans ?_⟩
  apply (add_le_add (step_lip hd hk hy (hs hx)) he).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ 1+d*k)) _).trans
  have hc : k*B*d^2 ≤ d*errorAt k B d t := by
    unfold errorAt
    have hh := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (show 0 ≤ ((k:ℝ)+1)*t by positivity))
      (show 0 ≤ d*(d*k*B) by positivity)
    linarith only [hh]
  calc
    _ ≤ errorAt k B d t * (((k:ℝ)+1)*d+1) := by linarith only [hc]
    _ ≤ errorAt k B d t * Real.exp (((k:ℝ)+1)*d) :=
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by unfold errorAt; positivity)
    _ = _ := by unfold errorAt; rw [mul_add,Real.exp_add]; ring

lemma step_size (hT : 0 < T) (hr : 0 < r) (k : ℝ≥0) (B : ℝ) :
    ∃ (n : ℕ) (d : ℝ), 0 < d ∧ n*d = T ∧ d < r ∧ d*k < 1 ∧ errorAt k B d T < r := by
  have he : Continuous (fun d => errorAt k B d T) := by unfold errorAt; fun_prop
  have hh : ∀ᶠ d : ℝ in 𝓝 0, d < r ∧ d*k < 1 ∧ errorAt k B d T < r := by
    have h1 : (0:ℝ)*k < 1 := by simp
    have h2 : errorAt k B 0 T < r := by simpa [errorAt] using hr
    exact (gt_mem_nhds hr : ∀ᶠ d : ℝ in 𝓝 0, d < r).and
      (((continuous_id.mul (continuous_const (y := (k:ℝ)))).continuousAt.eventually
        (gt_mem_nhds h1)).and (he.continuousAt.eventually (gt_mem_nhds h2)))
  obtain ⟨δ,hδ,hp⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨n,hn⟩ := exists_nat_gt (T/δ)
  have hn' := (show 0 < T/δ by positivity).trans hn
  have hd : 0 < T/n := by positivity
  refine ⟨n,T/n,hd,by field_simp,hp ?_⟩
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hd,div_lt_iff₀ hn',mul_comm]
  exact (div_lt_iff₀ hδ).mp hn

theorem finite_expansion (hF : ContDiff ℝ 1 F) (hS : IsCompact S) (hu : IsCompact U)
    (hf : forward F S) (hk : LipschitzOnWith k F U)
    (hb : ∀ x ∈ S, ‖F x‖ ≤ B) (hB : 0 ≤ B)
    (hc : 0 < c) (hr : 0 < r)
    (hne : ∀ x ∈ S, ∀ y, dist y x < r → y ∈ U)
    (hdet : ∀ x ∈ S, ∀ y, dist y x < r → ∀ t, 0 < t → t < r →
      1+c*t ≤ (linStep (fderiv ℝ F y) t).det) (hT : 0 < T) :
    (1+c*T)*volume.real S ≤ volume.real U := by
  obtain ⟨n,d,hd,hn,hdr,hdk,ht⟩ := step_size hT hr k B
  have hs : S ⊆ U := fun x hx => hne x hx x (by simpa using hr)
  have region {t : ℝ} (ht' : t ≤ T) {y : Vec} (hy : near S y (errorAt k B d t)) :
      y ∈ U ∧ 1+c*d ≤ (linStep (fderiv ℝ F y) d).det := by
    obtain ⟨x,hx,he⟩ := hy
    have he' : errorAt k B d t ≤ errorAt k B d T := by
      unfold errorAt
      gcongr
    have hh := he.trans_lt (he'.trans_lt ht)
    exact ⟨hne _ hx _ hh,hdet _ hx _ hh _ hd hdr⟩
  have iter (m : ℕ) (hm : m ≤ n) : ∃ V : Set Vec, IsCompact V ∧
      (∀ y ∈ V, near S y (errorAt k B d (m*d))) ∧
      (1+c*d)^m * volume.real S ≤ volume.real V := by
    induction m with
    | zero =>
      refine ⟨S,hS,fun y hy => ⟨y,hy,?_⟩,by simp⟩
      rw [dist_self]; unfold errorAt; positivity
    | succ m ih =>
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      obtain ⟨V,hV,hv,hvol⟩ := ih hm'
      have hmd : m*d ≤ T := hn ▸ mul_le_mul_of_nonneg_right (by exact_mod_cast hm') hd.le
      have hvu : V ⊆ U := fun y hy => (region hmd (hv y hy)).1
      refine ⟨step F d '' V,hV.image (cont_step hF d),?_,?_⟩
      · rintro _ ⟨y,hy,rfl⟩
        rw [Nat.cast_succ,add_mul,one_mul]
        exact error_step hk hd hs hb hB hf (by positivity) (hvu hy) (hv y hy)
      · rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left hvol (by positivity)).trans
          (volume_step hF hc hd hV ((step_inj hd hk hdk).mono hvu)
            (fun y hy => (region hmd (hv y hy)).2))
  obtain ⟨V,_,hv,hvol⟩ := iter n le_rfl
  have hvu : V ⊆ U := fun y hy => (region hn.le (hv y hy)).1
  have hw : 1+c*T ≤ (1+c*d)^n := by
    have hh := one_add_mul_le_pow (show -2 ≤ c*d by nlinarith) n
    rw [← hn]
    linarith only [hh]
  exact (mul_le_mul_of_nonneg_right hw measureReal_nonneg).trans
    (hvol.trans (measureReal_mono hvu hu.measure_lt_top.ne))

end BianchiAttractor

