module
public import Bianchi32.ScatterBounds

@[expose] public section
noncomputable section
namespace Bianchi32.Scatter
open BianchiZero BianchiAttractor Set Filter Free Flight.TrueFrame
open BianchiPast (Sector)
open scoped Topology

/-! The two remote potentials control the defects of the normal form.
The estimates for f, z and g have no inverse incidence factor. -/

variable {q p : State} {i j : Wall} {D H B : ℝ}

theorem distant (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) (hj : j ≠ i) :
    Est D (2*tiny H) (tiny (coord j (walls q))) (tiny (coord j (walls p))) := by
  have hh := tiny_pos H
  refine ⟨?_,?_,(tiny_lip (hu j hj) (hv j hj)).trans
    (mul_le_mul_of_nonneg_left (hc.pos j) (by positivity))⟩
  · rw [abs_of_pos (tiny_pos _)]
    linarith only [tiny_anti (hu j hj),hh]
  · rw [abs_of_pos (tiny_pos _)]
    linarith only [tiny_anti (hv j hj),hh]

theorem remote_frame (hi : i ≠ .curvature) (hq : Sector q) (hp : Sector p)
    (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) :
    Est D (2*tiny H) (ee q) (ee p) ∧ Est D (8*tiny H) (q 5^2) (p 5^2) ∧
    Est D (40*tiny H) (radial q) (radial p) ∧ Est D (48*tiny H) (q 4^2) (p 4^2) := by
  have h := tiny_pos H
  have hh := hc.nonneg
  have he : Est D (2*tiny H) (ee q) (ee p) := by
    rw [(exact_potentials hq).2.2.1,(exact_potentials hp).2.2.1]
    exact distant hu hv hc hi.symm
  obtain ⟨hr,hb,_⟩ := potentials hq hp hc
  have ha : Est D (8*tiny H) (q 5^2) (p 5^2) := by
    rw [(exact_potentials hq).2.2.2.1,(exact_potentials hp).2.2.2.1]
    exact (hb.mul he).mono hh (by linarith only [h])
  have hρ : Est D (40*tiny H) (radial q) (radial p) := by
    rw [(exact_potentials hq).2.2.2.2,(exact_potentials hp).2.2.2.2]
    have hm := (vel_est hq hp hc .frame1).sq.scale (12:ℝ)⁻¹
    simp only [coord] at hm
    simp only [div_eq_inv_mul]
    refine ((((Est.const hh 1).sub hm).sub hr).mul he).mono hh ?_
    norm_num
    linarith only [h]
  refine ⟨he,ha,hρ,?_⟩
  have hh' := (hρ.sub ha).mono hh (show 40*tiny H + 8*tiny H ≤ 48*tiny H by linarith)
  simpa only [radial,add_sub_cancel_right] using hh'

theorem remote_curve (hq : Sector q) (hp : Sector p)
    (hu : Far .curvature H q) (hv : Far .curvature H p) (hc : Close D q p) :
    Est D (2*tiny H) (q 2^2) (p 2^2) ∧ Est D (2*tiny H) (Bsq q) (Bsq p) ∧
    Est D (8*tiny H) (q 5^2) (p 5^2) := by
  have hb : Est D (2*tiny H) (Bsq q) (Bsq p) := by
    rw [(exact_potentials hq).2.1,(exact_potentials hp).2.1]
    exact distant (j := .frame3) hu hv hc (by intro h; cases h)
  refine ⟨?_,hb,?_⟩
  · rw [(exact_potentials hq).1,(exact_potentials hp).1]
    exact distant (j := .frame1) hu hv hc (by intro h; cases h)
  · rw [(exact_potentials hq).2.2.2.1,(exact_potentials hp).2.2.2.1]
    exact (hb.mul (potentials hq hp hc).2.2.1).mono hc.nonneg (by linarith only [tiny_pos H])

theorem defects (hq : Sector q) (hp : Sector p)
    (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) :
    Est D (200000*tiny H) (ef i q) (ef i p) ∧
    Est D (200000*tiny H) (ez i q) (ez i p) ∧
    Est D (400*tiny H) (el0 i q) (el0 i p) := by
  have hd := hc.nonneg
  have ht := tiny_pos H
  obtain ⟨hx,hz⟩ := coordinate_est hq hp hc
  have hf := (scalar_est i hd hq hp hc.dir).2.1
  cases i with
  | frame1 =>
    obtain ⟨_,ha,hρ,hn⟩ := remote_frame (by intro h; cases h) hq hp hu hv hc
    have hb : Est D (2*tiny H) (Bsq q) (Bsq p) := by
      rw [(exact_potentials hq).2.1,(exact_potentials hp).2.1]
      exact distant (j := .frame3) hu hv hc (by intro h; cases h)
    refine ⟨(((hρ.scale 2).mul hf).sub (hb.scale 6)).mono hd ?_,
      (((((hρ.scale 2).mul hx).sub (hb.scale 6)).add (ha.scale 6)).add (hn.scale 8)).mono hd ?_,
      (hρ.scale (-2)).mono hd ?_⟩ <;> norm_num <;> linarith only [ht]
  | frame3 =>
    obtain ⟨he,ha,hρ,hn⟩ := remote_frame (by intro h; cases h) hq hp hu hv hc
    have hr : Est D (2*tiny H) (q 2^2) (p 2^2) := by
      rw [(exact_potentials hq).1,(exact_potentials hp).1]
      exact distant (j := .frame1) hu hv hc (by intro h; cases h)
    refine ⟨(((((hρ.scale 2).mul hf).sub (hr.scale 6)).sub (hρ.scale 12)).add (ha.scale 3)).mono hd ?_,
      (((((hρ.scale 2).mul hz).add (hr.scale 6)).sub (hn.scale 4)).sub (ha.scale 3)).mono hd ?_,
      ((hρ.scale (-2)).add (he.scale 2)).mono hd ?_⟩ <;> norm_num <;> linarith only [ht]
  | curvature =>
    obtain ⟨hr,hb,ha⟩ := remote_curve hq hp hu hv hc
    have hw := width_est hx hd
    have hw' := inverse_est hq hp hx hd
    have hwerr := ((ha.scale 2).mul (hx.shift hd 3)).sub (hb.scale 6)
    have hc' := (hb.scale 6).add (ha.scale 2)
    have hz' := (((hr.scale 6).add ha).mul hw).add ((hz.sub (Est.const hd 2)).mul hc')
    refine ⟨((hwerr.scale 6).mul hw'.sq).mono hd ?_,
      (hz'.mul hw'.sq).mono hd ?_,(hc'.neg.mul hw').mono hd ?_⟩ <;>
      norm_num <;> linarith only [ht]

theorem energy_defect (hq : Sector q) (hp : Sector p)
    (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) :
    Est D (100000000*tiny H) (eg i q) (eg i p) := by
  have hd := hc.nonneg
  have ht := tiny_pos H
  obtain ⟨hf,_,hl⟩ := defects hq hp hu hv hc
  have hv' := (scalar_est i hd hq hp hc.dir).2.1
  have hn := (state_est i hq hp hc).2.2.1
  have h0 := (hn.scale (-2)).mul hl
  have h1 := (hv'.scale 2).mul hf
  cases i with
  | frame1 | frame3 => exact (h1.add h0).mono hd (by norm_num; linarith only [ht])
  | curvature =>
    obtain ⟨_,_,ha⟩ := remote_curve hq hp hu hv hc
    have hx := (coordinate_est hq hp hc).1
    have hw := inverse_est hq hp hx hd
    exact (h1.add (h0.sub (((hx.scale 36).mul ha).mul hw.sq))).mono hd
      (by norm_num; linarith only [ht])

theorem log_defect (hq : Sector q) (hp : Sector p)
    (hu : Far i H q) (hv : Far i H p) (hc : Close D q p) (hb : 1 ≤ B)
    (hrq : i = .curvature → 1 ≤ B^2*radius q)
    (hrp : i = .curvature → 1 ≤ B^2*radius p) :
    Est D (2000*B^4*tiny H) (el i q) (el i p) := by
  have hd := hc.nonneg
  have ht := tiny_pos H
  have he := (defects hq hp hu hv hc).2.2
  have hb4 := one_le_pow₀ hb (n := 4)
  have he' := mul_le_mul_of_nonneg_right hb4 ht.le
  cases i with
  | frame1 | frame3 => exact he.mono hd (by linarith only [ht,he'])
  | curvature =>
    have hr := (state_est .curvature hq hp hc).2.1
    have hr' := hr.inv (B := B^2) (C := 20*B^4) (by positivity) (hrq rfl) (hrp rfl)
      (by linarith only [hb4,pow_le_pow_right₀ hb (show 2 ≤ 4 by decide)])
      (by ring_nf; exact le_rfl) hd
    have hx := (coordinate_est hq hp hc).1
    have hB := (remote_curve hq hp hu hv hc).2.1
    exact (he.add (((hx.scale (3/2)).mul hB).mul hr')).mono hd
      (by norm_num; linarith only [ht,he'])

end Bianchi32.Scatter
