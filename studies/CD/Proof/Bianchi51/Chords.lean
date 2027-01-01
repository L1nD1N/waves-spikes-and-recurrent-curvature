module
public import Bianchi51.ChordsGeometry

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Set Filter
open BianchiZero BianchiAttractor
open scoped Real Topology

/-! Saturation by individual wall transitions. The Gauss equation
fixes the magnitude on each wall and the sign symmetry supplies the
second lift when the wall variable is signed. The Kasner circle is
approached through the nonnegative first frame wall. -/

variable {K : Set State} {q w : State} {i : Wall}

theorem wall_of_singles (hq : q ∈ singles) : ∃ i : Wall, WallState i q := by
  rw [singles_exact] at hq
  obtain ⟨hg,hr,ha,h23,h24,h34⟩ := hq
  by_cases h2 : q 2 = 0
  · rcases mul_eq_zero.mp h34 with h3 | h4
    · exact ⟨.curvature,hg,hr,ha,fun _ => h2,fun _ => h3,fun h => (h rfl).elim⟩
    · exact ⟨.frame3,hg,hr,ha,fun _ => h2,fun h => (h rfl).elim,fun _ => h4⟩
  exact ⟨.frame1,hg,hr,ha,fun h => (h rfl).elim,
    fun _ => (mul_eq_zero.mp h23).resolve_left h2,fun _ => (mul_eq_zero.mp h24).resolve_left h2⟩

theorem WallState.eq_or_flip (hq : WallState i q) (hw : WallState i w)
    (hx : q 0 = w 0) (hz : q 1 = w 1) : q = w ∨ q = flip w := by
  obtain ⟨hg,hr,ha,h2,h3,h4⟩ := hq
  obtain ⟨hg',hr',ha',h2',h3',h4'⟩ := hw
  have he : q 2^2 + q 3^2 + q 4^2 = w 2^2 + w 3^2 + w 4^2 := by
    have hu := hg.1
    have hv := hg'.1
    rw [gauss,hx,hz,ha] at hu
    rw [gauss,ha'] at hv
    linarith only [hu,hv]
  cases i with
  | frame1 =>
    have h3 := h3 (by simp)
    have h4 := h4 (by simp)
    have h3' := h3' (by simp)
    have h4' := h4' (by simp)
    rw [h3,h4,h3',h4'] at he
    have h2 := (sq_eq_sq₀ hr hr').mp (by linarith only [he])
    left
    funext j
    fin_cases j <;> simp [hx,hz,ha,ha',h2,h3,h4,h3',h4']
  | frame3 =>
    have h2 := h2 (by simp)
    have h4 := h4 (by simp)
    have h2' := h2' (by simp)
    have h4' := h4' (by simp)
    rw [h2,h4,h2',h4'] at he
    have he' : q 3^2 = w 3^2 := by linarith only [he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h3 | h3
    · left
      funext j
      fin_cases j <;> simp [hx,hz,ha,ha',h2,h3,h4,h2',h4']
    · right
      funext j
      fin_cases j <;> simp [flip,hx,hz,ha,ha',h2,h3,h4,h2',h4']
  | curvature =>
    have h2 := h2 (by simp)
    have h3 := h3 (by simp)
    have h2' := h2' (by simp)
    have h3' := h3' (by simp)
    rw [h2,h3,h2',h3'] at he
    have he' : q 4^2 = w 4^2 := by linarith only [he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with h4 | h4
    · left
      funext j
      fin_cases j <;> simp [hx,hz,ha,ha',h2,h3,h4,h2',h3']
    · right
      funext j
      fin_cases j <;> simp [flip,hx,hz,ha,ha',h2,h3,h4,h2',h3']

theorem WallState.interior_mem (hq : WallState i q)
    (hf : MapsTo flip K K)
    (hc : ∀ (i : Wall) (p : ℝ), coord i (wave p) < 0 → Chord K i (wave p))
    (h : q 0^2+q 0*q 1+q 1^2 < 3) : q ∈ K := by
  obtain ⟨p,hp,r,hr,hx,hz⟩ := incident_chord i _ _ h
  obtain ⟨w,hw,hi,hx',hz'⟩ := hc i p hp r hr
  rcases hq.eq_or_flip hi (hx.trans hx'.symm) (hz.trans hz'.symm) with rfl | rfl
  · exact hw
  · exact hf hw

namespace Chords

def radialFrame (x z t : ℝ) : State := ![t*x,t*z,√(1-t^2),0,0,0]

theorem radial_continuous (x z : ℝ) : Continuous (radialFrame x z) := by
  apply continuous_pi
  intro j
  fin_cases j <;> simp [radialFrame] <;> fun_prop

theorem radial_mem {x z t : ℝ} (he : x^2+x*z+z^2 = 3) (ht : t ∈ Ioo (0:ℝ) 1) :
    WallState .frame1 (radialFrame x z t) ∧
    (radialFrame x z t) 0^2+(radialFrame x z t) 0*(radialFrame x z t) 1+
      (radialFrame x z t) 1^2 < 3 := by
  have hs : t^2 < 1 := by nlinarith only [ht.1,ht.2]
  have hh : (t*x)^2+(t*x)*(t*z)+(t*z)^2 = 3*t^2 := by linear_combination t^2*he
  refine ⟨⟨⟨?_,?_⟩,Real.sqrt_nonneg _,rfl,fun h => (h rfl).elim,fun _ => rfl,fun _ => rfl⟩,?_⟩
  · change (t*x)^2+(t*x)*(t*z)+(t*z)^2+3*((√(1-t^2))^2+0^2+0^2+0^2)-3=0
    rw [hh,Real.sq_sqrt (sub_nonneg.mpr hs.le)]
    ring
  · simp [codazzi,radialFrame]
  · change (t*x)^2+(t*x)*(t*z)+(t*z)^2 < 3
    linarith only [hh,hs]

end Chords

theorem singles_of_chords {K : Set State} (hk : IsClosed K) (hf : MapsTo flip K K)
    (hc : ∀ (i : Wall) (p : ℝ), coord i (Transport.wave p) < 0 → Chord K i (Transport.wave p)) :
    singles ⊆ K := by
  intro q hq
  obtain ⟨i,hi⟩ := wall_of_singles hq
  by_cases hu : q 0^2+q 0*q 1+q 1^2 < 3
  · exact hi.interior_mem hf hc hu
  have he := hi.1.1
  unfold gauss at he
  have h2 : q 2 = 0 := by
    nlinarith only [he,not_lt.mp hu,sq_nonneg (q 3),sq_nonneg (q 4),sq_nonneg (q 5)]
  have h3 : q 3 = 0 := by
    nlinarith only [he,not_lt.mp hu,sq_nonneg (q 2),sq_nonneg (q 4),sq_nonneg (q 5)]
  have h4 : q 4 = 0 := by
    nlinarith only [he,not_lt.mp hu,sq_nonneg (q 2),sq_nonneg (q 3),sq_nonneg (q 5)]
  have h5 := hi.2.2.1
  rw [h2,h3,h4,h5] at he
  have hh : q 0^2+q 0*q 1+q 1^2 = 3 := by linarith only [he]
  have ht : Chords.radialFrame (q 0) (q 1) 1 = q := by
    funext j
    fin_cases j <;> simp [Chords.radialFrame,h2,h3,h4,h5]
  refine hk.mem_of_tendsto
    (tendsto_nhdsWithin_of_tendsto_nhds (s := Iio (1:ℝ))
      ((Chords.radial_continuous _ _).tendsto' 1 q ht)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t h
  obtain ⟨hw,hw'⟩ := Chords.radial_mem hh h
  exact hw.interior_mem hf hc hw'

end Bianchi51
