module
public import Bianchi51.Main
public import Nonlinear.TrapBase

@[expose] public section
noncomputable section
namespace Nonlinear.Gate
open BianchiZero BianchiPast BianchiAttractor Bianchi32 Bianchi32.Chamber
  Bianchi32.Chamber.Basis2 Bianchi32.Transport Bianchi32.Flight Bianchi51
  Nonlinear.Trap Set Filter
open scoped Topology

/-! A ray with a strict logarithmic gap between the last two walls
has negligible frame potential relative to the curvature potential.
The momentum constraint eliminates the sign of the curvature lift. -/

variable {d : ℕ → Data} {T : ℕ → ℝ} {Y P : W}

private theorem tiny_of_scaled {b : ℕ → ℝ} {a : ℝ} (ht : Tendsto T atTop atTop)
    (hb : Tendsto (fun n => b n / T n) atTop (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun n => Free.tiny (b n)) atTop (𝓝 0) := by
  have hb' : Tendsto b atTop atTop := by
    refine (hb.pos_mul_atTop ha ht).congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  simpa only [Function.comp_def, Free.tiny, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hb'.const_mul_atTop (by norm_num : (0:ℝ) < 2))

private theorem ray_potentials (ht : Tendsto T atTop atTop)
    (hr : AtRay d T Y P) (hy : Inside Y) :
    Tendsto (fun n => Bsq (orbit (d n).val 0)) atTop (𝓝 0) ∧
    Tendsto (fun n => orbit (d n).val 0 2 ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ee (orbit (d n).val 0)) atTop (𝓝 0) := by
  have ha (i : Wall) := tiny_of_scaled ht (hr.logs i) (hy i)
  have he (n : ℕ) := Free.exact_potentials (Free.sector (d n) 0)
  exact ⟨(ha .frame3).congr (fun n => (he n).2.1.symm),
    (ha .frame1).congr (fun n => (he n).1.symm),
    (ha .curvature).congr (fun n => (he n).2.2.1.symm)⟩

private theorem relative_potential (ht : Tendsto T atTop atTop)
    (hr : AtRay d T Y P) (hu : Y.v < Y.u) :
    Tendsto (fun n => Bsq (orbit (d n).val 0) / ee (orbit (d n).val 0))
      atTop (𝓝 0) := by
  have gap : Tendsto (fun n => (uu (orbit (d n).val 0) - vv (orbit (d n).val 0)) / T n)
      atTop (𝓝 (Y.u - Y.v)) := by
    simp_rw [sub_div]
    exact (hr.logs .frame3).sub (hr.logs .curvature)
  refine (tiny_of_scaled ht gap (sub_pos.mpr hu)).congr (fun n => ?_)
  have he := Free.exact_potentials (Free.sector (d n) 0)
  rw [he.2.1, he.2.2.1, Free.tiny, mul_sub, Real.exp_sub]
  rfl

private theorem ratio_eq {q : State} (hq : Sector q) (hhq : hh q ≠ 0) :
    ss q / hh q = - q 0 / (2 * hh q ^ 2) := by
  rw [← mixed hq.1 hq.2.1]
  field_simp

/-- The tube only needs the second frame wall to be farther than the
curvature wall. No sign hypothesis is required for the lift. -/
theorem ray_entry (ht : Tendsto T atTop atTop) (hr : AtRay d T Y P) (hy : Inside Y)
    (hu : Y.v < Y.u) (hz : 9 / 10 < Z P + X P / 2) {δ : ℝ} (hδ : 0 < δ) :
    (∀ᶠ n in atTop, Ready δ (orbit (d n).val 0)) ∧
    Tendsto (fun n => score (orbit (d n).val 0)) atTop (𝓝 (-5 * X P / 2 - 4)) := by
  obtain ⟨hb,hm,he⟩ := ray_potentials ht hr hy
  have hh2 : Tendsto (fun n => hh (orbit (d n).val 0) ^ 2) atTop (𝓝 1) := by
    refine (show Tendsto (fun n => 1 - ee (orbit (d n).val 0)) atTop (𝓝 1) from
      by simpa using he.const_sub 1).congr (fun n => ?_)
    exact (sub_eq_of_eq_add (hsq (Free.sector (d n) 0).2.1).symm)
  have hn : ∀ᶠ n in atTop, hh (orbit (d n).val 0) ≠ 0 := by
    filter_upwards [hh2.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with n hp
    exact fun h => by simp [h] at hp
  constructor
  · have hsmall := (hb.add hm).eventually_lt_const (by norm_num : (0:ℝ) + 0 < 1 / 100)
    have hzz := (hr.z.add (hr.x.div_const 2))
    have hsep := ((hb.const_mul 10).const_add (9 / 10)).eventually_lt hzz
      (by simpa using hz)
    have hgap := ((relative_potential ht hr hu).const_mul 100).eventually_lt_const
      (by simpa using hδ : (100:ℝ) * 0 < δ)
    filter_upwards [hn,hsmall,hsep,hgap] with n hhq h₁ h₂ h₃
    have hepos : 0 < ee (orbit (d n).val 0) := by
      rw [(Free.exact_potentials (Free.sector (d n) 0)).2.2.1]
      exact Free.tiny_pos _
    rw [← mul_div_assoc] at h₃
    exact ⟨hhq,h₁,h₂,(div_lt_iff₀ hepos).mp h₃⟩
  · have hlim := ((hh2.const_add 4).mul
      (hr.x.neg.div (hh2.const_mul 2) (by norm_num))).sub_const 4
    rw [show (4 + (1:ℝ)) * (- X P / (2 * 1)) - 4 = -5 * X P / 2 - 4 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [hn] with n hn'
    rw [score, ratio_eq (Free.sector (d n) 0) hn']
    rfl

end Nonlinear.Gate
