module
public import Bianchi51.Common

@[expose] public section
noncomputable section
namespace Bianchi51
open Bianchi32 Bianchi32.Chamber Bianchi32.Transport Bianchi32.Flight Set Filter
open BianchiZero BianchiAttractor Bianchi32.Free Bianchi32.Flight.TrueFrame
open Bianchi32.Flight.Passage
open BianchiPast (Sector)
open scoped Topology

namespace Traversal

/-! Estimates along a single actual passage. The scalar invariant is the
tangential shear for a frame wall, and the secant slope for a curvature
wall. It need only be nearly constant while the other walls are distant. -/

variable {i : Wall} {q : State} {L t : ℝ} {d : Data}

def conserved (i : Wall) (x z : ℝ) : ℝ :=
  match i with
  | .frame1 => x
  | .frame3 => z
  | .curvature => TrueCurve.slope x z

theorem err_pos (L : ℝ) : 0 < err L := mul_pos (by norm_num) (tiny_pos _)

theorem normal_lower (hq : Sector q) (hl : Far i L q) :
    -(2*err L) ≤ coord i (accel q) := by
  by_cases hi : i = .curvature
  · subst i
    have hu := (TrueCurve.far_rates hq hl).2.2
    simp [coord,accel,vel,ray,field,radial,Bsq] at hu ⊢
    linarith only [hu]
  · linarith only [(far_estimates hi hq hl).2.2.1,err_pos L]

theorem conserved_change (ht : 0 ≤ t) (hf : ∀ s ∈ Icc 0 t, Far i L (orbit d.val s)) :
    |conserved i (orbit d.val t 0) (orbit d.val t 1) -
      conserved i (orbit d.val 0 0) (orbit d.val 0 1)| ≤ err L * t := by
  cases i with
  | frame1 | frame3 => exact tangent_change (by intro h; cases h) ht hf
  | curvature =>
    exact scalar_error (TrueCurve.slope_deriv (orbit_path d.val)) ht
      (fun s hs => (TrueCurve.far_rates (sector d s) (hf s hs)).2.1)

theorem passive_small (hq : Sector q) (hl : Far i L q) :
    q 5^2 ≤ tiny L ∧ (i ≠ .frame1 → q 2^2 ≤ tiny L) ∧
    (i ≠ .frame3 → q 3^2 ≤ tiny L) ∧ (i ≠ .curvature → q 4^2 ≤ tiny L) := by
  obtain ⟨hm,hu,hv,he,_⟩ := exact_potentials hq
  have hb (h : i ≠ .frame3) : Bsq q ≤ tiny L :=
    hu.trans_le (tiny_anti (hl .frame3 (Ne.symm h)))
  refine ⟨?_,fun h => hm.trans_le (tiny_anti (hl .frame1 (Ne.symm h))),?_,
    fun h => (TrueCurve.n_bound hq).trans (tiny_anti (hl .curvature (Ne.symm h)))⟩
  · by_cases hi : i = .frame3
    · subst i
      have hb' : Bsq q ≤ 1 := by
        linarith only [sphere hq.1 hq.2.1,sq_nonneg (zz q),sq_nonneg (ss q),sq_nonneg (q 2)]
      rw [he,hv]
      exact (mul_le_of_le_one_left (tiny_pos _).le hb').trans
        (tiny_anti (hl .curvature (by intro e; cases e)))
    · have h := hb hi
      unfold Bsq at h
      linarith only [h,sq_nonneg (q 3)]
  · intro hi
    have h := hb hi
    unfold Bsq at h
    linarith only [h,sq_nonneg (q 5)]

variable {P : W}

theorem reflected_positive (hr : Regular P) (hr' : Regular (unitDir (reflect i P)))
    (hi : coord i P < 0) :
    0 < coord i (unitDir (reflect i P)) := by
  by_cases h : i = .curvature
  · subst i
    have hq := TrueCurve.exiting hr hi
    have hh := hr'.1
    change height (TrueCurve.outgoing P) = 1 at hh
    change 0 < (TrueCurve.outgoing P).v
    simp only [height,X] at hh hq
    linarith only [hh,hq]
  · rw [reflected h hr]
    cases i with
    | frame1 | frame3 => exact neg_pos.mpr hi
    | curvature => contradiction

theorem interpolate (hr : Regular P) (hr' : Regular (unitDir (reflect i P)))
    {r : ℝ} (hs : q ∈ space)
    (hn : coord i (vel q) =
      (1-r)*coord i P + r*coord i (unitDir (reflect i P)))
    (hc : conserved i (q 0) (q 1) = conserved i (X P) (Z P)) :
    q 0 = (1-r)*X P + r*X (unitDir (reflect i P)) ∧
    q 1 = (1-r)*Z P + r*Z (unitDir (reflect i P)) := by
  cases i with
  | frame1 =>
    have he := reflected (i := .frame1) (by intro e; cases e) hr
    rw [he] at hn ⊢
    simp only [coord,reflect,vel,ray,X,Z,conserved] at hn hc ⊢
    constructor <;> linarith only [hn,hc]
  | frame3 =>
    have he := reflected (i := .frame3) (by intro e; cases e) hr
    rw [he] at hn ⊢
    simp only [coord,reflect,vel,ray,X,Z,conserved] at hn hc ⊢
    constructor <;> linarith only [hn,hc]
  | curvature =>
    have hv (A : W) (h : Regular A) : coord .curvature A = 2+2*X A := by
      have hh := h.1
      simp only [coord,X,height] at hh ⊢
      linarith
    have hu : q 0 = (1-r)*X P + r*X (unitDir (reflect .curvature P)) := by
      rw [hv P hr,hv _ hr'] at hn
      change 2+2*q 0 = _ at hn
      linarith only [hn]
    refine ⟨hu,?_⟩
    have hx : q 0+4 ≠ 0 := by linarith only [(abs_le.mp (BianchiPast.coord _ hs 0)).1]
    have hp : X P+4 ≠ 0 := by linarith only [TrueCurve.x_lower hr]
    change (q 1-2)/(q 0+4) = (Z P-2)/(X P+4) at hc
    rw [div_eq_div_iff hx hp,hu] at hc
    obtain ⟨hd,hx',hz'⟩ := TrueCurve.exit_chart hr
    change q 1 = (1-r)*Z P + r*Z (TrueCurve.outgoing P)
    change (q 1-2)*(X P+4) = (Z P-2)*((1-r)*X P+r*X (TrueCurve.outgoing P)+4) at hc
    rw [hx'] at hc
    rw [hz']
    apply mul_right_cancel₀ hp
    linear_combination hc

end Traversal
end Bianchi51
