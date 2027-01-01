module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Set
open scoped Real

/-! All three reflections have the same normal form in homogeneous
coordinates. Moving a timelike point along its wall normal meets the
light cone at two points exchanged by the reflection. The affine
weights in the shear plane acquire a factor of the corresponding height. -/

namespace Chords

def normal : Wall → W
  | .frame1 => ⟨2,-1,0⟩
  | .frame3 => ⟨-1,2,-2⟩
  | .curvature => ⟨0,-2,2⟩

theorem normal_height (i : Wall) : height (normal i) ≤ 0 := by
  cases i <;> norm_num [normal,height]

theorem normal_gram (i : Wall) (Y : W) :
    gram Y (normal i) = -coord i Y/6 ∧ gram (normal i) (normal i) = -1/3 := by
  cases i <;> simp only [gram,height,X,Z,normal,coord] <;> constructor <;> ring

theorem normal_shift (i : Wall) (Y : W) (t : ℝ) :
    coord i (joint Y (normal i) (-t)) = coord i Y-2*t ∧
    reflect i (joint Y (normal i) (-t)) = joint Y (normal i) (t-coord i Y) := by
  cases i <;> simp only [normal,coord,reflect,joint,W.mk.injEq] <;> ring_nf <;> simp

theorem intersection (i : Wall) (Y : W) (hh : height Y = 1) (hg : 0 < gram Y Y) :
    ∃ (s t : ℝ), 0 < s ∧ 0 < t ∧
      let A := joint Y (normal i) (-t)
      0 < height A ∧ gram A A = 0 ∧ coord i A < 0 ∧
      reflect i A = joint Y (normal i) s := by
  let c := coord i Y
  let u := √(c^2+12*gram Y Y)
  let t := (c+u)/2
  have hc : |c| < u := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith only [hg])
  have hu : u^2 = c^2+12*gram Y Y := Real.sq_sqrt (by positivity)
  have ht : 0 < t := by unfold t; linarith only [hc,neg_le_abs c]
  refine ⟨t-c,t,by unfold t; linarith only [hc,le_abs_self c],ht,?_,?_,?_,(normal_shift i Y t).2⟩
  · rw [Co.height_joint,hh]
    exact add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ht.le) (normal_height i))
  · rw [Co.gram_joint_self,(normal_gram i Y).1,(normal_gram i Y).2]
    unfold t c at *
    linear_combination -hu/12
  · rw [(normal_shift i Y t).1]
    change c-2*t < 0
    unfold t
    linarith only [hc,abs_nonneg c]

theorem shear_mix (F : W → ℝ)
    (hj : ∀ Y N t, F (joint Y N t) = F Y + t*F N)
    (hm : ∀ a Y, F (mulW a Y) = a*F Y)
    {Y N P Q : W} {s t a b : ℝ} (hd : 0 < s+t)
    (hA : mulW a P = joint Y N (-t)) (hB : mulW b Q = joint Y N s)
    (hs : s*a + t*b = s+t) :
    F Y = (1-t*b/(s+t))*F P + t*b/(s+t)*F Q := by
  have ha := congrArg F hA
  have hb := congrArg F hB
  rw [hj,hm] at ha hb
  rw [show 1-t*b/(s+t) = s*a/(s+t) by
    field_simp; linarith only [hs]]
  field_simp
  linear_combination -s * ha - t * hb

end Chords

/-- Every shear in the open Kasner ellipse is strictly between the
endpoints of an incident reflected ray, for each of the three walls. -/
theorem incident_chord (i : Wall) (x z : ℝ) (h : x^2+x*z+z^2 < 3) :
    ∃ p : ℝ, coord i (wave p) < 0 ∧ ∃ r ∈ Ioo (0:ℝ) 1,
      x = (1-r)*X (wave p) + r*X (unitDir (reflect i (wave p))) ∧
      z = (1-r)*Z (wave p) + r*Z (unitDir (reflect i (wave p))) := by
  let Y := ray x z
  obtain ⟨hh,hx,hz,hg⟩ := ray_components x z
  obtain ⟨s,t,hs,ht,ha,hn,hi,he⟩ := Chords.intersection i Y hh
    (by change 0 < gram (ray x z) (ray x z); rw [hg]; linarith only [h])
  let A := joint Y (Chords.normal i) (-t)
  let a := height A
  let b := height (reflect i A)
  obtain ⟨p,_,hp⟩ := Occ.wave_of_null hn ha
  change mulW a (wave p) = A at hp
  have hi' : coord i (wave p) < 0 := by
    change coord i A < 0 at hi
    rw [← hp,Quant.coord_scale] at hi
    exact neg_of_mul_neg_right hi ha.le
  have hd : 0 < height (reflect i (wave p)) :=
    lt_of_lt_of_le (by norm_num) (Quant.unit_incident (Co.unit_wave p) hi').1
  have hb : b = a * height (reflect i (wave p)) := by
    unfold b
    rw [← hp,Co.reflect_mulW,Co.height_mulW]
  have hb' : 0 < b := hb.symm ▸ mul_pos ha hd
  have hB : mulW b (unitDir (reflect i (wave p))) = joint Y (Chords.normal i) s := by
    change reflect i A = _ at he
    rw [← he,← hp,Co.reflect_mulW,unitDir,Co.mulW_mulW,hb,mul_inv_cancel_right₀ hd.ne']
  have hu : s*a+t*b = s+t := by
    unfold b a A
    rw [he,Co.height_joint,Co.height_joint]
    change height Y = 1 at hh
    rw [hh]
    ring
  have hst := add_pos hs ht
  refine ⟨p,hi',t*b/(s+t),⟨div_pos (mul_pos ht hb') hst,
    (div_lt_one hst).mpr (by linarith only [hu,mul_pos hs ha])⟩,?_,?_⟩
  · exact hx.symm.trans (Chords.shear_mix X
      (by intros; unfold X joint; ring) (by intros; unfold X mulW; ring) hst hp hB hu)
  · exact hz.symm.trans (Chords.shear_mix Z
      (by intros; unfold Z joint; ring) (by intros; unfold Z mulW; ring) hst hp hB hu)

end Bianchi51
